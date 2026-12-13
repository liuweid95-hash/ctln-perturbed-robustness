#!/usr/bin/env python3
"""
Exact pure-Python figure and pgfplots data generator for Paper 4 (v1.0):
  - Theorem 2.1: Exact local target-free clique robustness radius (including exact
    quadratic cross-coupled off-neuron invasion threshold eta_off(k, r)).
  - Theorems 3.4 & 3.5: Global safety phase diagram & optimal operating point q_opt.
  - Theorem 4.1 & Corollary 4.3: Dimension-free CPG robustness on C_3 + RK4 ODE trajectories.
Generates 3 standalone SVG figures in ../figures/ and pgfplots data in ../data/.
"""

import math
import os


def eta_pos(k, eps):
    return eps / (2 * k - 3)


def eta_hurw(k, eps):
    return eps / (k - 1)


def eta_off_exact(k, r, eps, delta):
    if r >= k:
        return (k * delta + (k - 1) * eps) / (2 * k - 1)
    B = 2 * r * eps + r * (delta + eps) * (2 * k - 2 * r - 1)
    C = -eps * (r * delta + (r - 1) * eps)
    return (-B + math.sqrt(B * B - 4 * (2 * r - 1) * C)) / (2 * (2 * r - 1))


def build_cycle_W(k, eps, delta, dW_val=0.0):
    W = [[0.0] * k for _ in range(k)]
    for i in range(k):
        for j in range(k):
            if i == j:
                W[i][j] = 0.0
            elif (j + 1) % k == i:
                W[i][j] = -1.0 + eps + dW_val
            else:
                W[i][j] = -1.0 - delta + dW_val
    return W


def rk4_ctln(W, x0, dt=0.02, T=80.0):
    n = len(x0)
    x = x0[:]
    steps = int(T / dt)
    ts = [0.0]
    xs = [x[:]]

    def f(state):
        out = [0.0] * n
        for i in range(n):
            s = 1.0
            for j in range(n):
                s += W[i][j] * state[j]
            out[i] = -state[i] + (s if s > 0.0 else 0.0)
        return out

    for step in range(1, steps + 1):
        k1 = f(x)
        k2 = f([x[i] + 0.5 * dt * k1[i] for i in range(n)])
        k3 = f([x[i] + 0.5 * dt * k2[i] for i in range(n)])
        k4 = f([x[i] + dt * k3[i] for i in range(n)])
        x = [x[i] + (dt / 6.0) * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) for i in range(n)]
        if step % 5 == 0:
            ts.append(step * dt)
            xs.append(x[:])
    return ts, xs


def svg_header(w, h):
    return (
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" '
        f'viewBox="0 0 {w} {h}" style="background:#ffffff;font-family:Helvetica,Arial,sans-serif;">\n'
    )


def generate_fig1_svg(out_path, data_path):
    W, H = 960, 395
    s = [svg_header(W, H)]
    eps, delta = 0.25, 0.50

    def lx(k):
        return 75 + (k - 2) / 8.0 * 370

    def ly(eta):
        return 325 - (eta / 0.28) * 280

    s.append('<text x="260" y="26" text-anchor="middle" font-size="13.5" font-weight="bold" fill="#1a1a1a">(a) Exact Local Failure Boundaries (&#x3B5;=0.25, &#x3B4;=0.50)</text>\n')
    for et in [0.0, 0.05, 0.10, 0.15, 0.20, 0.25]:
        y = ly(et)
        s.append(f'<line x1="75" y1="{y:.1f}" x2="445" y2="{y:.1f}" stroke="#e5e7eb" stroke-width="1"/>\n')
        s.append(f'<text x="68" y="{y+4:.1f}" text-anchor="end" font-size="11" fill="#4b5563">{et:.2f}</text>\n')
    for k in range(2, 11):
        x = lx(k)
        s.append(f'<line x1="{x:.1f}" y1="45" x2="{x:.1f}" y2="325" stroke="#f3f4f6" stroke-width="1"/>\n')
        s.append(f'<text x="{x:.1f}" y="343" text-anchor="middle" font-size="11" fill="#4b5563">{k}</text>\n')
    s.append('<rect x="75" y="45" width="370" height="280" fill="none" stroke="#374151" stroke-width="1.2"/>\n')
    s.append('<text x="260" y="368" text-anchor="middle" font-size="12" fill="#111827">Clique size k</text>\n')
    s.append('<text x="24" y="185" text-anchor="middle" font-size="12" fill="#111827" transform="rotate(-90 24 185)">Perturbation radius &#x3B7;</text>\n')

    ks = [2 + 0.1 * i for i in range(81)]
    safe_pts = [f"{lx(2):.1f},{ly(0):.1f}"]
    for k in ks:
        safe_pts.append(f"{lx(k):.1f},{ly(min(eta_pos(k, eps), eta_off_exact(k, 1, eps, delta))):.1f}")
    safe_pts.append(f"{lx(10):.1f},{ly(0):.1f}")
    s.append(f'<polygon points="{" ".join(safe_pts)}" fill="#dbeafe" fill-opacity="0.70"/>\n')

    def poly(fn, color, dash=""):
        pts = " ".join(f"{lx(k):.1f},{ly(min(fn(k), 0.28)):.1f}" for k in ks)
        da = f' stroke-dasharray="{dash}"' if dash else ""
        s.append(f'<polyline points="{pts}" fill="none" stroke="{color}" stroke-width="2.2"{da}/>\n')

    poly(lambda k: eta_off_exact(k, 1, eps, delta), "#dc2626")
    poly(lambda k: eta_pos(k, eps), "#1d4ed8", "6,3")
    poly(lambda k: eta_hurw(k, eps), "#059669", "2,3")

    for k in range(2, 11):
        for fn, col in [(lambda k: eta_off_exact(k, 1, eps, delta), "#dc2626"),
                        (lambda k: eta_pos(k, eps), "#1d4ed8"),
                        (lambda k: eta_hurw(k, eps), "#059669")]:
            s.append(f'<circle cx="{lx(k):.1f}" cy="{ly(min(fn(k), 0.28)):.1f}" r="2.8" fill="{col}"/>\n')

    s.append('<rect x="210" y="56" width="225" height="72" fill="#ffffff" fill-opacity="0.93" stroke="#d1d5db" rx="4"/>\n')
    s.append('<line x1="220" y1="73" x2="244" y2="73" stroke="#dc2626" stroke-width="2.2"/><text x="250" y="77" font-size="10.5" fill="#111827">&#x3B7;_off(k, r=1) (cross-coupled invasion)</text>\n')
    s.append('<line x1="220" y1="93" x2="244" y2="93" stroke="#1d4ed8" stroke-width="2.2" stroke-dasharray="6,3"/><text x="250" y="97" font-size="10.5" fill="#111827">&#x3B7;_pos = &#x3B5;/(2k&#x2212;3) (support collapse)</text>\n')
    s.append('<line x1="220" y1="113" x2="244" y2="113" stroke="#059669" stroke-width="2.2" stroke-dasharray="2,3"/><text x="250" y="117" font-size="10.5" fill="#111827">&#x3B7;_Hurw = &#x3B5;/(k&#x2212;1) (Hurwitz bound)</text>\n')

    # Right panel: Minimum quantization bit-width b*(k, q) for r=1
    def rx(k):
        return 545 + (k - 2) / 14.0 * 380

    def ry(b):
        return 325 - ((b - 2.0) / 9.0) * 280

    s.append('<text x="735" y="26" text-anchor="middle" font-size="13.5" font-weight="bold" fill="#1a1a1a">(b) Minimum Bit-Width b*(k, q) (r=1, &#x3B4;=0.50)</text>\n')
    for bt in [2, 4, 6, 8, 10]:
        y = ry(bt)
        s.append(f'<line x1="545" y1="{y:.1f}" x2="925" y2="{y:.1f}" stroke="#e5e7eb" stroke-width="1"/>\n')
        s.append(f'<text x="538" y="{y+4:.1f}" text-anchor="end" font-size="11" fill="#4b5563">{bt}</text>\n')
    for b_hw, lbl in [(4, "INT4"), (8, "INT8")]:
        y = ry(b_hw)
        s.append(f'<line x1="545" y1="{y:.1f}" x2="925" y2="{y:.1f}" stroke="#9ca3af" stroke-width="1.2" stroke-dasharray="4,4"/>\n')
        s.append(f'<text x="920" y="{y-4:.1f}" text-anchor="end" font-size="10" font-weight="bold" fill="#6b7280">{lbl}</text>\n')
    for k in [2, 4, 6, 8, 10, 12, 14, 16]:
        s.append(f'<text x="{rx(k):.1f}" y="343" text-anchor="middle" font-size="11" fill="#4b5563">{k}</text>\n')
    s.append('<rect x="545" y="45" width="380" height="280" fill="none" stroke="#374151" stroke-width="1.2"/>\n')
    s.append('<text x="735" y="368" text-anchor="middle" font-size="12" fill="#111827">Clique size k</text>\n')
    s.append('<text x="502" y="185" text-anchor="middle" font-size="12" fill="#111827" transform="rotate(-90 502 185)">Required bits b*</text>\n')

    with open(data_path, "w") as df:
        df.write("k eta_off_r1 eta_pos eta_hurw b_q15 b_q3 b_q10 b_q25\n")
        for k in range(2, 17):
            eo = eta_off_exact(k, 1, eps, delta)
            ep = eta_pos(k, eps)
            eh = eta_hurw(k, eps)
            bs = []
            for qv in [1.5, 3.0, 10.0, 25.0]:
                ev = 0.5 / (qv + 0.5)
                ex = min(eta_pos(k, ev), eta_off_exact(k, 1, ev, 0.5))
                bs.append(math.log2(1.5 / (2.0 * ex)))
            df.write(f"{k} {eo:.6f} {ep:.6f} {eh:.6f} {bs[0]:.4f} {bs[1]:.4f} {bs[2]:.4f} {bs[3]:.4f}\n")

    for q_val, col, dash in [(1.5, "#059669", ""), (3.0, "#1d4ed8", "6,3"), (10.0, "#d97706", "3,2"), (25.0, "#dc2626", "1,2")]:
        ev = 0.5 / (q_val + 0.5)
        pts = []
        for k in range(2, 17):
            ex = min(eta_pos(k, ev), eta_off_exact(k, 1, ev, 0.5))
            bv = math.log2(1.5 / (2.0 * ex))
            pts.append(f"{rx(k):.1f},{ry(min(bv, 11.0)):.1f}")
        da = f' stroke-dasharray="{dash}"' if dash else ""
        s.append(f'<polyline points="{" ".join(pts)}" fill="none" stroke="{col}" stroke-width="2.2"{da}/>\n')

    s.append('<rect x="556" y="54" width="132" height="82" fill="#ffffff" fill-opacity="0.93" stroke="#d1d5db" rx="4"/>\n')
    for idx, (lbl, col, dash) in enumerate([("q = 1.5 (&#x3B5;=0.25)", "#059669", ""),
                                            ("q = 3.0 (&#x3B5;=0.14)", "#1d4ed8", "6,3"),
                                            ("q = 10  (&#x3B5;=0.05)", "#d97706", "3,2"),
                                            ("q = 25  (&#x3B5;=0.02)", "#dc2626", "1,2")]):
        y = 70 + idx * 18
        da = f' stroke-dasharray="{dash}"' if dash else ""
        s.append(f'<line x1="564" y1="{y}" x2="586" y2="{y}" stroke="{col}" stroke-width="2.2"{da}/><text x="592" y="{y+4}" font-size="10.5" fill="#111827">{lbl}</text>\n')

    s.append('</svg>\n')
    with open(out_path, "w") as f:
        f.writelines(s)


def generate_fig2_svg(out_path, data_path):
    W, H = 720, 400
    s = [svg_header(W, H)]
    delta, n, k_mem = 0.5, 10, 3

    def px(q):
        return 85 + (q - 7.5) / 17.5 * 595

    def py(eta):
        return 330 - (eta / 0.012) * 275

    s.append('<text x="380" y="28" text-anchor="middle" font-size="13" font-weight="bold" fill="#1a1a1a">(q, &#x3B7;) Certified Global Safety Phase Diagram (n=10, k=3, r=3, &#x3B4;=0.50, incl. Zero-Row Cond.)</text>\n')
    for et in [0.0, 0.002, 0.004, 0.006, 0.008, 0.010, 0.012]:
        y = py(et)
        s.append(f'<line x1="85" y1="{y:.1f}" x2="680" y2="{y:.1f}" stroke="#e5e7eb" stroke-width="1"/>\n')
        s.append(f'<text x="77" y="{y+4:.1f}" text-anchor="end" font-size="11" fill="#4b5563">{et:.3f}</text>\n')
    for qt in [8, 10, 12, 15, 18, 21, 25]:
        x = px(qt)
        s.append(f'<line x1="{x:.1f}" y1="55" x2="{x:.1f}" y2="330" stroke="#f3f4f6" stroke-width="1"/>\n')
        s.append(f'<text x="{x:.1f}" y="348" text-anchor="middle" font-size="11" fill="#4b5563">{qt}</text>\n')
    s.append('<rect x="85" y="55" width="595" height="275" fill="none" stroke="#374151" stroke-width="1.2"/>\n')
    s.append('<text x="382" y="376" text-anchor="middle" font-size="12" fill="#111827">Inhibition ratio q = &#x3B4;(1&#x2212;&#x3B5;)/&#x3B5;</text>\n')
    s.append('<text x="20" y="192" text-anchor="middle" font-size="12" fill="#111827" transform="rotate(-90 20 192)">Max weight perturbation &#x3B7;</text>\n')

    def eta_loc_fn(q):
        ev = delta / (q + delta)
        return eta_pos(k_mem, ev)

    def eta_c2_fn(q):
        ev = delta / (q + delta)
        if (delta + ev) * (1.0 - ev) / ev <= 0.5 * (n - 1) * (2.0 - ev):
            return 0.0
        lo, hi = 0.0, 1.0 - ev
        for _ in range(70):
            mid = 0.5 * (lo + hi)
            lhs = (delta + ev) * (1.0 - ev - mid) / (ev + mid)
            rhs = 0.5 * (n - 1) * (2.0 - ev - mid)
            if lhs >= rhs:
                lo = mid
            else:
                hi = mid
        return lo

    def eta_zrow_fn(q):
        """Exact upper bound of Lemma 3.3 zero-row condition at d = n:
        2*(n-1)*eta/(eps+eta) <= 1 - (eps+eta)/(delta+eps)."""
        ev = delta / (q + delta)
        B = 2.0 * (n - 1.0) * (delta + ev) + ev - delta
        C = -delta * ev
        root = (-B + math.sqrt(B * B - 4.0 * C)) / 2.0
        return max(0.0, min(root, 1.0 - ev))

    qs = [7.5 + 0.05 * i for i in range(351)]
    poly_pts = [f"{px(7.5):.1f},{py(0.0):.1f}"]
    best_q, best_eta = 7.5, 0.0
    rows_dat = []
    for i, q in enumerate(qs):
        el = eta_loc_fn(q)
        ec2 = eta_c2_fn(q)
        ezr = eta_zrow_fn(q)
        eg = min(ec2, ezr)
        m = min(el, eg)
        if m > best_eta:
            best_eta = m
            best_q = q
        poly_pts.append(f"{px(q):.1f},{py(min(m, 0.012)):.1f}")
        if i % 5 == 0:
            rows_dat.append((q, el, ec2, ezr, eg, m))
    # Fine refinement around best_q
    for j in range(-200, 201):
        qf = best_q + j * 0.0005
        if qf < 7.5:
            continue
        mf = min(eta_loc_fn(qf), eta_c2_fn(qf), eta_zrow_fn(qf))
        if mf > best_eta:
            best_eta = mf
            best_q = qf
    # Insert exact certified peak point into pgfplots table so fill-between vertex aligns cleanly
    rows_dat.append((
        best_q,
        eta_loc_fn(best_q),
        eta_c2_fn(best_q),
        eta_zrow_fn(best_q),
        min(eta_c2_fn(best_q), eta_zrow_fn(best_q)),
        best_eta,
    ))
    rows_dat.sort(key=lambda row: row[0])
    poly_pts.append(f"{px(25.0):.1f},{py(0.0):.1f}")
    s.append(f'<polygon points="{" ".join(poly_pts)}" fill="#d1fae5" fill-opacity="0.75"/>\n')

    pts_loc = " ".join(f"{px(q):.1f},{py(min(eta_loc_fn(q), 0.012)):.1f}" for q in qs)
    pts_c2 = " ".join(f"{px(q):.1f},{py(min(eta_c2_fn(q), 0.012)):.1f}" for q in qs)
    pts_zr = " ".join(f"{px(q):.1f},{py(min(eta_zrow_fn(q), 0.012)):.1f}" for q in qs)
    s.append(f'<polyline points="{pts_loc}" fill="none" stroke="#1d4ed8" stroke-width="2.2"/>\n')
    s.append(f'<polyline points="{pts_c2}" fill="none" stroke="#dc2626" stroke-width="2.2" stroke-dasharray="7,3"/>\n')
    s.append(f'<polyline points="{pts_zr}" fill="none" stroke="#7c3aed" stroke-width="2.2" stroke-dasharray="3,2"/>\n')

    ox, oy = px(best_q), py(best_eta)
    s.append(f'<circle cx="{ox:.1f}" cy="{oy:.1f}" r="5.5" fill="#059669" stroke="#ffffff" stroke-width="1.5"/>\n')
    s.append(f'<line x1="{ox:.1f}" y1="{oy:.1f}" x2="{ox:.1f}" y2="330" stroke="#059669" stroke-width="1.2" stroke-dasharray="3,3"/>\n')
    s.append(f'<text x="{ox+10:.1f}" y="{oy-10:.1f}" font-size="11.5" font-weight="bold" fill="#065f46">Certified peak: q_opt &#x2248; {best_q:.2f}, &#x3B7;* &#x2248; {best_eta:.5f}</text>\n')
    s.append('<text x="410" y="315" text-anchor="middle" font-size="11.5" font-weight="bold" fill="#065f46">Certified Global Safe Region (Thm. 3.4 + Lem. 3.3)</text>\n')

    s.append('<rect x="378" y="62" width="290" height="78" fill="#ffffff" fill-opacity="0.93" stroke="#d1d5db" rx="4"/>\n')
    s.append('<line x1="388" y1="80" x2="415" y2="80" stroke="#1d4ed8" stroke-width="2.2"/><text x="423" y="84" font-size="10.5" fill="#111827">Local clique survival &#x3B7;_pos = &#x3B5;/(2k&#x2212;3)</text>\n')
    s.append('<line x1="388" y1="101" x2="415" y2="101" stroke="#dc2626" stroke-width="2.2" stroke-dasharray="7,3"/><text x="423" y="105" font-size="10.5" fill="#111827">c_2 exclusion boundary (Thm. 3.4)</text>\n')
    s.append('<line x1="388" y1="122" x2="415" y2="122" stroke="#7c3aed" stroke-width="2.2" stroke-dasharray="3,2"/><text x="423" y="126" font-size="10.5" fill="#111827">Zero-row condition (Lem. 3.3, d=n)</text>\n')
    s.append('</svg>\n')
    with open(out_path, "w") as f:
        f.writelines(s)
    with open(data_path, "w") as f:
        f.write("q eta_loc eta_c2 eta_zrow eta_2a eta_min\n")
        for q, el, ec2, ezr, eg, m in rows_dat:
            f.write(f"{q:.4f} {el:.6f} {ec2:.6f} {ezr:.6f} {eg:.6f} {m:.6f}\n")
    print(f"Fig 2 certified sweet spot (incl. Lemma 3.3 zero-row): q_opt={best_q:.4f}, eta*={best_eta:.6f}")


def generate_fig3_svg(out_path, data_dir):
    x0 = [0.60, 0.25, 0.15]
    ts_d, xs_d = rk4_ctln(build_cycle_W(3, 0.25, 0.50, dW_val=0.18), x0, dt=0.02, T=80.0)
    ts_o, xs_o = rk4_ctln(build_cycle_W(3, 0.25, 0.75, dW_val=0.18), x0, dt=0.02, T=80.0)

    tail_d = [row[0] for t, row in zip(ts_d, xs_d) if t >= 60.0]
    tail_o = [row[0] for t, row in zip(ts_o, xs_o) if t >= 60.0]
    print(f"Fig 3 ODE (eta=0.18, t in [60,80]): default amp={max(tail_d)-min(tail_d):.4f} (lockup), optimal amp={max(tail_o)-min(tail_o):.4f} (cycle)")

    for name, ts, xs in [("c3_default.dat", ts_d, xs_d), ("c3_optimal.dat", ts_o, xs_o)]:
        with open(os.path.join(data_dir, name), "w") as f:
            f.write("t x1 x2 x3\n")
            for idx in range(0, len(ts), 4):
                f.write(f"{ts[idx]:.2f} {xs[idx][0]:.5f} {xs[idx][1]:.5f} {xs[idx][2]:.5f}\n")

    W, H = 920, 360
    s = [svg_header(W, H)]
    panels = [
        (70, 440, ts_d, xs_d, "(a) Default &#x3B4; = 2&#x3B5; = 0.50 (&#x3B7;_CPG = 0.125) at &#x3B7; = 0.18: Lockup"),
        (515, 885, ts_o, xs_o, "(b) Optimal &#x3B4; = 3&#x3B5; = 0.75 (&#x3B7;_CPG = 0.250) at &#x3B7; = 0.18: Robust Cycle"),
    ]
    colors = ["#1d4ed8", "#dc2626", "#059669"]
    for x0p, x1p, ts, xs, title in panels:
        mid = 0.5 * (x0p + x1p)
        s.append(f'<text x="{mid:.1f}" y="26" text-anchor="middle" font-size="13" font-weight="bold" fill="#1a1a1a">{title}</text>\n')
        for yt in [0.0, 0.2, 0.4, 0.6, 0.8]:
            y = 305 - (yt / 0.8) * 255
            s.append(f'<line x1="{x0p}" y1="{y:.1f}" x2="{x1p}" y2="{y:.1f}" stroke="#e5e7eb" stroke-width="1"/>\n')
            s.append(f'<text x="{x0p-7}" y="{y+4:.1f}" text-anchor="end" font-size="10.5" fill="#4b5563">{yt:.1f}</text>\n')
        for tt in [0, 20, 40, 60, 80]:
            x = x0p + (tt / 80.0) * (x1p - x0p)
            s.append(f'<text x="{x:.1f}" y="322" text-anchor="middle" font-size="10.5" fill="#4b5563">{tt}</text>\n')
        s.append(f'<rect x="{x0p}" y="50" width="{x1p-x0p}" height="255" fill="none" stroke="#374151" stroke-width="1.2"/>\n')
        s.append(f'<text x="{mid:.1f}" y="346" text-anchor="middle" font-size="11.5" fill="#111827">Time t</text>\n')
        for neuron in range(3):
            pts = []
            for idx in range(0, len(ts), 2):
                x = x0p + (ts[idx] / 80.0) * (x1p - x0p)
                y = 305 - (min(xs[idx][neuron], 0.8) / 0.8) * 255
                pts.append(f"{x:.1f},{y:.1f}")
            s.append(f'<polyline points="{" ".join(pts)}" fill="none" stroke="{colors[neuron]}" stroke-width="1.8" stroke-opacity="0.9"/>\n')
    s.append('<text x="22" y="178" text-anchor="middle" font-size="11.5" fill="#111827" transform="rotate(-90 22 178)">Firing rate x_i(t)</text>\n')
    s.append('</svg>\n')
    with open(out_path, "w") as f:
        f.writelines(s)


if __name__ == "__main__":
    base = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    fig_dir = os.path.join(base, "figures")
    data_dir = os.path.join(base, "data")
    os.makedirs(fig_dir, exist_ok=True)
    os.makedirs(data_dir, exist_ok=True)

    generate_fig1_svg(os.path.join(fig_dir, "fig1_clique_phases.svg"), os.path.join(data_dir, "fig1_clique.dat"))
    generate_fig2_svg(os.path.join(fig_dir, "fig2_global_tradeoff.svg"), os.path.join(data_dir, "fig2_phase.dat"))
    generate_fig3_svg(os.path.join(fig_dir, "fig3_cpg_ode.svg"), data_dir)
    print("DONE: 3 SVG figures and 4 pgfplots .dat files generated.")
