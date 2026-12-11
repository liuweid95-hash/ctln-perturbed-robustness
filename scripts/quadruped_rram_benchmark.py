#!/usr/bin/env python3
"""
Quadruped Gait CPG & Neuromorphic RRAM/Quantization Stress-Test Benchmark
for Paper 4 (Section 5.1 / Table 2 / Figure 4).

Tests two canonical quadruped gait motifs from Alvarez-Morrison-Curto (2026):
  1. Walk CPG (directed 4-cycle C_4: LF -> RH -> RF -> LH -> LF)
  2. Bound/Trot Cyclic-Union CPG (6 neurons: {1,2} -> {3} -> {4,5} -> {6} -> {1,2})

Compares literature default (eps=0.25, delta=2*eps=0.50) vs our Corollary 4.3
optimal design law (eps=0.25, delta=3*eps=0.75) under:
  (A) Uniform b-bit fixed-point quantization (b = 2, 3, 4, 5, 6)
  (B) i.i.d. RRAM Gaussian weight variability sigma in [0.04, 0.32] (40 trials each)
  (C) Worst-case adversarial uniform shift dW_ij = +eta in [0.05, 0.30]

Outputs:
  - data/quadruped_rram.dat (for pgfplots Fig. 4 in Paper4_Perturbed_CTLN_v1.0.tex)
  - figures/fig4_quadruped_rram.svg (standalone SVG preview)
"""

import math
import os
import random


def build_walk_c4_adj():
    # 0 -> 1 -> 2 -> 3 -> 0
    A = [[0] * 4 for _ in range(4)]
    for j in range(4):
        A[(j + 1) % 4][j] = 1  # edge j -> i stored at A[i][j]
    return A


def build_bound_cyclic_union_adj():
    # 6 neurons: block0={0,1} (2-clique), block1={2}, block2={3,4} (2-clique), block3={5}
    # Cyclic union: block0 -> block1 -> block2 -> block3 -> block0
    A = [[0] * 6 for _ in range(6)]
    blocks = [[0, 1], [2], [3, 4], [5]]
    # Intra-block cliques
    for b in blocks:
        for i in b:
            for j in b:
                if i != j:
                    A[i][j] = 1
    # Inter-block cyclic edges
    for bi in range(4):
        src = blocks[bi]
        dst = blocks[(bi + 1) % 4]
        for j in src:
            for i in dst:
                A[i][j] = 1
    return A


def build_W(adj, eps, delta):
    n = len(adj)
    W = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                W[i][j] = 0.0
            elif adj[i][j] == 1:
                W[i][j] = -1.0 + eps
            else:
                W[i][j] = -1.0 - delta
    return W


def quantize_W(W, b, delta):
    """Uniform b-bit quantization on [-(1+delta), 0] with zero diagonal preserved."""
    n = len(W)
    levels = (1 << b) - 1
    scale = (1.0 + delta) / levels
    Wq = [[0.0] * n for _ in range(n)]
    max_err = 0.0
    for i in range(n):
        for j in range(n):
            if i == j:
                Wq[i][j] = 0.0
            else:
                # Map w in [-(1+delta), 0] to integer in [0, levels]
                q_int = round(-W[i][j] / scale)
                q_int = max(0, min(levels, q_int))
                val = -q_int * scale
                Wq[i][j] = val
                err = abs(val - W[i][j])
                if err > max_err:
                    max_err = err
    return Wq, max_err


def rk4_tail_amplitude(W, x0, dt=0.05, T=90.0):
    """Fast RK4 integration returning tail oscillation amplitude on t in [65, 90]."""
    n = len(x0)
    x = x0[:]
    steps = int(T / dt)
    tail_start = int(65.0 / dt)
    lo = [1e9] * n
    hi = [-1e9] * n

    for step in range(1, steps + 1):
        # k1
        k1 = [0.0] * n
        for i in range(n):
            s = 1.0
            Wi = W[i]
            for j in range(n):
                s += Wi[j] * x[j]
            k1[i] = -x[i] + (s if s > 0.0 else 0.0)
        # k2
        x2 = [x[i] + 0.5 * dt * k1[i] for i in range(n)]
        k2 = [0.0] * n
        for i in range(n):
            s = 1.0
            Wi = W[i]
            for j in range(n):
                s += Wi[j] * x2[j]
            k2[i] = -x2[i] + (s if s > 0.0 else 0.0)
        # k3
        x3 = [x[i] + 0.5 * dt * k2[i] for i in range(n)]
        k3 = [0.0] * n
        for i in range(n):
            s = 1.0
            Wi = W[i]
            for j in range(n):
                s += Wi[j] * x3[j]
            k3[i] = -x3[i] + (s if s > 0.0 else 0.0)
        # k4
        x4 = [x[i] + dt * k3[i] for i in range(n)]
        k4 = [0.0] * n
        for i in range(n):
            s = 1.0
            Wi = W[i]
            for j in range(n):
                s += Wi[j] * x4[j]
            k4[i] = -x4[i] + (s if s > 0.0 else 0.0)

        for i in range(n):
            x[i] += (dt / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i])
            if x[i] < 0.0:
                x[i] = 0.0
            if step >= tail_start:
                if x[i] < lo[i]:
                    lo[i] = x[i]
                if x[i] > hi[i]:
                    hi[i] = x[i]

    amps = [hi[i] - lo[i] for i in range(n)]
    return min(amps), sum(amps) / n


def run_benchmark():
    rng = random.Random(20261211)
    eps = 0.25
    adj_walk = build_walk_c4_adj()
    adj_bound = build_bound_cyclic_union_adj()

    print("=== EXPERIMENT A: UNIFORM b-BIT QUANTIZATION (eps=0.25) ===")
    for name, adj, x0 in [
        ("Walk C_4 (n=4)", adj_walk, [0.7, 0.2, 0.1, 0.05]),
        ("Bound Cyclic-Union (n=6)", adj_bound, [0.6, 0.55, 0.1, 0.05, 0.05, 0.1]),
    ]:
        print(f"\n--- {name} ---")
        for b in [2, 3, 4, 5, 6]:
            for label, delta in [("Default d=2e=0.50", 0.50), ("Optimal d=3e=0.75", 0.75)]:
                W = build_W(adj, eps, delta)
                Wq, err = quantize_W(W, b, delta)
                min_amp, mean_amp = rk4_tail_amplitude(Wq, x0)
                status = "SURVIVES" if min_amp > 0.05 else "LOCKUP"
                print(f"  {b}-bit | {label} | max_qerr={err:.4f} | min_amp={min_amp:.4f} | {status}")

    print("\n=== EXPERIMENT B: RRAM GAUSSIAN VARIABILITY (40 trials/pt, eps=0.25) ===")
    sigmas = [0.04, 0.08, 0.12, 0.16, 0.20, 0.24, 0.28, 0.32]
    n_trials = 40
    rram_rows = []
    for sig in sigmas:
        row = [sig]
        for adj in [adj_walk, adj_bound]:
            n = len(adj)
            for delta in [0.50, 0.75]:
                W0 = build_W(adj, eps, delta)
                surv = 0
                for _ in range(n_trials):
                    Wp = [[0.0] * n for _ in range(n)]
                    for i in range(n):
                        for j in range(n):
                            if i != j:
                                Wp[i][j] = W0[i][j] + rng.gauss(0.0, sig)
                    x0 = [rng.uniform(0.05, 0.8) for _ in range(n)]
                    min_amp, _ = rk4_tail_amplitude(Wp, x0, dt=0.05, T=75.0)
                    if min_amp > 0.05:
                        surv += 1
                row.append(100.0 * surv / n_trials)
        rram_rows.append(row)
        print(
            f"  sigma={sig:.2f} | Walk(2e)={row[1]:5.1f}% Walk(3e)={row[2]:5.1f}% | "
            f"Bound(2e)={row[3]:5.1f}% Bound(3e)={row[4]:5.1f}%"
        )

    print("\n=== EXPERIMENT C: ADVERSARIAL UNIFORM +eta SWEEP (Walk C_4, eps=0.25) ===")
    etas = [0.05, 0.10, 0.15, 0.20, 0.22, 0.25, 0.28, 0.30]
    for eta in etas:
        amps = []
        for delta in [0.50, 0.75]:
            W0 = build_W(adj_walk, eps, delta)
            Wp = [[0.0 if i == j else W0[i][j] + eta for j in range(4)] for i in range(4)]
            min_amp, _ = rk4_tail_amplitude(Wp, [0.7, 0.2, 0.1, 0.05], dt=0.05, T=90.0)
            amps.append(min_amp)
        print(f"  eta={eta:.2f} | Walk(d=2e) amp={amps[0]:.4f} | Walk(d=3e) amp={amps[1]:.4f}")

    # Export data for pgfplots & standalone SVG
    base = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    dat_path = os.path.join(base, "data", "quadruped_rram.dat")
    with open(dat_path, "w") as f:
        f.write("sigma walk_def walk_opt bound_def bound_opt\n")
        for r in rram_rows:
            f.write(f"{r[0]:.2f} {r[1]:.1f} {r[2]:.1f} {r[3]:.1f} {r[4]:.1f}\n")

    svg_path = os.path.join(base, "figures", "fig4_quadruped_rram.svg")
    generate_fig4_svg(svg_path, rram_rows)
    print(f"\nSaved {dat_path} and {svg_path}")


def generate_fig4_svg(out_path, rows):
    W, H = 920, 370
    s = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" '
        f'viewBox="0 0 {W} {H}" style="background:#ffffff;font-family:Helvetica,Arial,sans-serif;">\n'
    ]
    panels = [
        (75, 440, 1, 2, "(a) Quadruped Walk CPG (C_4, n=4): RRAM Noise Survival"),
        (515, 880, 3, 4, "(b) Quadruped Bound/Trot CPG (Cyclic Union, n=6): RRAM Survival"),
    ]
    for x0, x1, c_def, c_opt, title in panels:
        mid = 0.5 * (x0 + x1)
        s.append(f'<text x="{mid:.1f}" y="26" text-anchor="middle" font-size="13" font-weight="bold" fill="#1a1a1a">{title}</text>\n')
        for yt in [0, 25, 50, 75, 100]:
            y = 305 - (yt / 100.0) * 255
            s.append(f'<line x1="{x0}" y1="{y:.1f}" x2="{x1}" y2="{y:.1f}" stroke="#e5e7eb" stroke-width="1"/>\n')
            s.append(f'<text x="{x0-7}" y="{y+4:.1f}" text-anchor="end" font-size="10.5" fill="#4b5563">{yt}%</text>\n')
        for st in [0.04, 0.12, 0.20, 0.28]:
            x = x0 + ((st - 0.04) / 0.28) * (x1 - x0)
            s.append(f'<text x="{x:.1f}" y="322" text-anchor="middle" font-size="10.5" fill="#4b5563">{st:.2f}</text>\n')
        s.append(f'<rect x="{x0}" y="50" width="{x1-x0}" height="255" fill="none" stroke="#374151" stroke-width="1.2"/>\n')
        s.append(f'<text x="{mid:.1f}" y="348" text-anchor="middle" font-size="11.5" fill="#111827">Gaussian RRAM weight std &#x3C3;</text>\n')

        pts_d = " ".join(f"{x0 + ((r[0]-0.04)/0.28)*(x1-x0):.1f},{305 - (r[c_def]/100.0)*255:.1f}" for r in rows)
        pts_o = " ".join(f"{x0 + ((r[0]-0.04)/0.28)*(x1-x0):.1f},{305 - (r[c_opt]/100.0)*255:.1f}" for r in rows)
        s.append(f'<polyline points="{pts_d}" fill="none" stroke="#dc2626" stroke-width="2.3" stroke-dasharray="6,3"/>\n')
        s.append(f'<polyline points="{pts_o}" fill="none" stroke="#059669" stroke-width="2.4"/>\n')
        for r in rows:
            x = x0 + ((r[0] - 0.04) / 0.28) * (x1 - x0)
            s.append(f'<circle cx="{x:.1f}" cy="{305 - (r[c_def]/100.0)*255:.1f}" r="3.2" fill="#dc2626"/>\n')
            s.append(f'<circle cx="{x:.1f}" cy="{305 - (r[c_opt]/100.0)*255:.1f}" r="3.2" fill="#059669"/>\n')

        # Legend
        s.append(f'<rect x="{x0+10}" y="242" width="185" height="52" fill="#ffffff" fill-opacity="0.93" stroke="#d1d5db" rx="4"/>\n')
        s.append(f'<line x1="{x0+18}" y1="259" x2="{x0+42}" y2="259" stroke="#059669" stroke-width="2.4"/><text x="{x0+48}" y="263" font-size="10.5" fill="#111827">Optimal &#x3B4;=3&#x3B5;=0.75 (Thm. 3)</text>\n')
        s.append(f'<line x1="{x0+18}" y1="279" x2="{x0+42}" y2="279" stroke="#dc2626" stroke-width="2.3" stroke-dasharray="6,3"/><text x="{x0+48}" y="283" font-size="10.5" fill="#111827">Default &#x3B4;=2&#x3B5;=0.50</text>\n')

    s.append('<text x="20" y="178" text-anchor="middle" font-size="11.5" fill="#111827" transform="rotate(-90 20 178)">Gait survival rate (%)</text>\n')
    s.append('</svg>\n')
    with open(out_path, "w") as f:
        f.writelines(s)


if __name__ == "__main__":
    run_benchmark()
