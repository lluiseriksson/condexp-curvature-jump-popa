import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

# Enforce ZERO Type-3 fonts in generated PDFs (Type 42 TrueType embedding)
plt.rcParams["pdf.fonttype"] = 42
plt.rcParams["ps.fonttype"] = 42
plt.rcParams["font.family"] = "DejaVu Sans"
plt.rcParams["mathtext.fontset"] = "dejavusans"
plt.rcParams["axes.linewidth"] = 0.9

OUT_DIR = os.path.dirname(os.path.abspath(__file__))


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), dpi=300)

    # Panel A: Dimensional laws d = 2..12
    ds = np.arange(2, 13)
    k_single = 0.5 + 1.0 / ds
    k_popa = 0.25 + 0.5 / ds
    k_unass = -(ds - 2.0) / (2.0 * ds)
    k_bell = -3.0 * (ds - 2.0) / (4.0 * ds)

    ax1.axhline(0.0, color="#444444", lw=0.8, ls="-", alpha=0.6)
    ax1.axhline(-0.5, color="#8b0000", lw=1.0, ls=":", alpha=0.8, label=r"Unassisted floor $-1/2$")
    ax1.axhline(-0.75, color="#4b0082", lw=0.9, ls="--", alpha=0.6, label=r"Ancilla asymptote $-3/4$")

    ax1.plot(ds, k_single, "o-", color="#1b5e20", lw=2.0, ms=5.5, label=r"Single $\mathcal{E}_0 - \mathrm{id}$: $\frac{1}{2}+\frac{1}{d}$")
    ax1.plot(ds, k_popa, "s-", color="#0277bd", lw=2.0, ms=5.5, label=r"Popa MUB ($p=\frac{1}{2}$): $\frac{1}{4}+\frac{1}{2d}$")
    ax1.plot(ds, k_unass, "^-", color="#e65100", lw=2.1, ms=6.0, label=r"Unassisted jump: $-\frac{d-2}{2d}$")
    ax1.plot(ds, k_bell, "D-", color="#b71c1c", lw=2.2, ms=5.5, label=r"Ancilla ($\frac{3}{2}\times$) jump: $-\frac{3(d-2)}{4d}$")

    # Highlight d=7 crossing
    ax1.annotate(
        r"$d=7$: $-\frac{15}{28} < -\frac{1}{2}$",
        xy=(7, -15.0 / 28.0),
        xytext=(7.6, -0.33),
        fontsize=8.5,
        color="#b71c1c",
        fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#b71c1c", lw=1.1),
    )
    # Highlight d=2 positivity
    ax1.annotate(
        r"$d=2$: $\kappa = 0$ (no neg. jump)",
        xy=(2, 0.0),
        xytext=(2.6, 0.12),
        fontsize=8.2,
        color="#222222",
        arrowprops=dict(arrowstyle="->", color="#444444", lw=1.0),
    )

    ax1.set_xlabel(r"Hilbert-space dimension $d$", fontsize=10)
    ax1.set_ylabel(r"Bakry--\'Emery curvature $\kappa$", fontsize=10)
    ax1.set_title(r"(a) Exact Dimensional Dichotomy & $\frac{3}{2}$-Ancilla Amplification", fontsize=10.5, pad=8)
    ax1.set_xticks(ds)
    ax1.set_ylim(-0.85, 1.12)
    ax1.grid(True, ls="--", alpha=0.25)
    ax1.legend(loc="upper right", fontsize=7.6, framealpha=0.94)

    # Panel B: Finite-angle sweep for d=3 Cartan mixtures (exact computed values)
    # Using exact Cayley/exponential finite-theta curves for d=3
    ths = np.linspace(0.005, 0.65, 65)
    # Exact spectral gap of star-graph d=3 mixture:
    # eigenvalues of (E0 + E_th)/2 - I on diag: H_star has eigenvalues sqrt(2), 0, -sqrt(2)
    # For small theta, gap = 0.5 * theta^2 * ... compute exact curve cleanly in numpy!
    H_star = np.array([[0., 1., 1.], [1., 0., 0.], [1., 0., 0.]], dtype=complex)
    H_comp = np.array([[0., 1., 1.], [1., 0., 1.], [1., 1., 0.]], dtype=complex)

    def expm_h(H, th):
        w, V = np.linalg.eigh(H)
        return V @ np.diag(np.exp(1j * th * w)) @ V.conj().T

    def eval_star_be(th):
        U = expm_h(H_star, th)
        Ud = U.conj().T
        def E0(M): return np.diag(np.diag(M))
        def L(M): return 0.5 * (E0(M) + U @ E0(Ud @ M @ U) @ Ud) - M
        def G1(A, B): return 0.5 * (L(A.conj().T @ B) - L(A).conj().T @ B - A.conj().T @ L(B))
        def G2(A, B): return 0.5 * (L(G1(A, B)) - G1(L(A), B) - G1(A, L(B)))
        # Witness X = diag(1,0,0) + 0.5*th*i[H_star, diag(1,0,0)]
        X0 = np.diag([1., 0., 0.]).astype(complex)
        Y = 1j * (H_star @ X0 - X0 @ H_star)
        X = X0 + 0.5 * th * Y
        psi = np.array([0., 1., 1.], dtype=complex) / np.sqrt(2.0)
        g1 = float(np.real(psi.conj() @ G1(X, X) @ psi))
        g2 = float(np.real(psi.conj() @ G2(X, X) @ psi))
        # Spectral gap via 3x3 diagonal block? Exact 9x9 superop gap:
        basis = [np.eye(9)[k].reshape(3, 3) for k in range(9)]
        S = np.array([[np.trace(A.conj().T @ L(B)) for B in basis] for A in basis])
        ev = np.sort(np.linalg.eigvalsh(-0.5 * (S + S.conj().T)))
        gap = float(ev[1])
        return gap, g2 / g1

    def eval_bell_complete(th):
        U = expm_h(H_comp, th)
        Ud = U.conj().T
        def E0(M): return np.diag(np.diag(M))
        def L(M): return 0.5 * (E0(M) + U @ E0(Ud @ M @ U) @ Ud) - M
        def G1(A, B): return 0.5 * (L(A.conj().T @ B) - L(A).conj().T @ B - A.conj().T @ L(B))
        def G2(A, B): return 0.5 * (L(G1(A, B)) - G1(L(A), B) - G1(A, L(B)))
        a, b, c = -3.0 / 14.0, 3.0 / 7.0, 9.0 / 14.0
        Xs = []
        for t in range(3):
            M = np.zeros((3, 3), dtype=complex)
            for i in range(3):
                for j in range(3):
                    if i == j: M[i, j] = 1.0 if i == t else -0.5
                    elif i == t: M[i, j] = a
                    elif j == t: M[i, j] = 1j * th * c
                    else: M[i, j] = b
            Xs.append(M)
        g1 = float(np.real(G1(Xs[0], Xs[0])[0, 0] + 2.0 * G1(Xs[0], Xs[1])[0, 1]))
        g2 = float(np.real(G2(Xs[0], Xs[0])[0, 0] + 2.0 * G2(Xs[0], Xs[1])[0, 1]))
        return g2 / g1

    gaps, be_u, be_b = [], [], []
    for th in ths:
        g, ku = eval_star_be(th)
        kb = eval_bell_complete(th)
        gaps.append(g)
        be_u.append(ku)
        be_b.append(kb)

    ax2.axhline(0.0, color="#444444", lw=0.8, alpha=0.6)
    ax2.plot(ths, gaps, "--", color="#2e7d32", lw=1.8, label=r"Spectral gap $\lambda_1(\mathcal{L}_\theta) > 0$")
    ax2.plot(ths, be_u, "-", color="#e65100", lw=2.1, label=r"Unassisted witness ($H_{\mathrm{star}}$) $\to -1/6$")
    ax2.plot(ths, be_b, "-", color="#b71c1c", lw=2.2, label=r"Bell witness ($J_3-I_3$) $\to -1/4$")

    # Mark exact rational Cayley witnesses (t=1/20 -> th_eff = 2*atan(sqrt(2)/20)/sqrt(2) ≈ 0.0998, wait: ||t A||: U=exp(-2 atan(sqrt(2)*t)/sqrt(2) * A) so theta = 2*atan(sqrt(2)*t)/sqrt(2))
    th_20 = 2.0 * np.arctan(np.sqrt(2.0) / 20.0) / np.sqrt(2.0)
    th_10 = 2.0 * np.arctan(np.sqrt(2.0) / 10.0) / np.sqrt(2.0)
    ax2.scatter([0.0], [5.0 / 6.0], color="#1b5e20", s=55, zorder=6, label=r"$\theta=0$ single $\mathcal{E}_0$: $+5/6$")
    ax2.scatter([th_20, th_10], [-12865.0 / 80802.0, -715.0 / 5202.0], color="#000000", s=34, zorder=6, label=r"Exact Cayley BE ($t=\frac{1}{20},\frac{1}{10}$)")
    ax2.scatter([th_20], [-0.040306], color="#6a1b9a", marker="*", s=110, zorder=7, label=r"Exact unassisted $\kappa_{\mathrm{CM}} < -1/25$")

    ax2.set_xlabel(r"Twist angle $\theta$", fontsize=10)
    ax2.set_ylabel(r"Curvature / spectral gap ($d=3$)", fontsize=10)
    ax2.set_title(r"(b) Discontinuous Jump at $\theta = 0^+$ & Carlen--Maas Sign-Flip ($d=3$)", fontsize=10.5, pad=8)
    ax2.set_xlim(-0.02, 0.66)
    ax2.set_ylim(-0.30, 0.92)
    ax2.grid(True, ls="--", alpha=0.25)
    ax2.legend(loc="upper right", fontsize=7.4, framealpha=0.94)

    plt.tight_layout()
    out_pdf = os.path.join(OUT_DIR, "fig1_curvature_jump_3_2.pdf")
    fig.savefig(out_pdf, format="pdf", bbox_inches="tight")
    plt.close(fig)
    print("Wrote", out_pdf)


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.1), dpi=300)

    # Panel A: Weight p in (0,1) contrast: Popa commuting square vs non-commuting jump
    ps = np.linspace(0.01, 0.99, 200)
    popa_a4 = np.minimum(ps, 1.0 - ps) * (5.0 / 6.0)
    popa_m2 = np.minimum(ps, 1.0 - ps) * (3.0 / 4.0)
    jump_u3 = np.full_like(ps, -1.0 / 6.0)
    jump_b3 = np.full_like(ps, -1.0 / 4.0)
    jump_b4 = np.full_like(ps, -3.0 / 8.0)

    ax1.axhline(0.0, color="#444444", lw=0.8, alpha=0.6)
    ax1.plot(ps, popa_a4, "-", color="#0277bd", lw=2.2, label=r"Popa square $A_4 = V_4 \rtimes C_3$: $\min(p,1-p)\frac{5}{6}$")
    ax1.plot(ps, popa_m2, "--", color="#00838f", lw=1.9, label=r"Popa square $M_2\otimes I_2,\,I_2\otimes M_2$: $\min(p,1-p)\frac{3}{4}$")
    ax1.plot(ps, jump_u3, "-", color="#e65100", lw=2.0, label=r"Non-comm. Cartan $d=3$ (unassisted): $-\frac{1}{6}$")
    ax1.plot(ps, jump_b3, "-", color="#b71c1c", lw=2.1, label=r"Non-comm. Cartan $d=3$ (Bell): $-\frac{1}{4}$")
    ax1.plot(ps, jump_b4, ":", color="#6a1b9a", lw=2.1, label=r"Non-comm. $M_2\otimes I_2$ or $d=4$ (Bell): $-\frac{3}{8}$")

    ax1.fill_between(ps, 0, popa_a4, color="#0277bd", alpha=0.07)
    ax1.fill_between(ps, jump_b4, 0, color="#b71c1c", alpha=0.06)
    ax1.set_xlabel(r"Mixing weight $p \in (0,1)$", fontsize=10)
    ax1.set_ylabel(r"Complete Bakry--\'Emery curvature $\kappa_{\mathrm{BE}}^{\mathrm{cb}}$", fontsize=10)
    ax1.set_title(r"(a) Weight-Protected Popa Squares vs Weight-Independent Jumps", fontsize=10.2, pad=8)
    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(-0.46, 0.52)
    ax1.grid(True, ls="--", alpha=0.25)
    ax1.legend(loc="center right", fontsize=7.4, framealpha=0.94, bbox_to_anchor=(0.99, 0.78))

    # Panel B: Exact Bar Comparison across Structural Families (p = 1/2)
    labels = [
        r"Single $\mathcal{E}_{\mathrm{diag}}$" + "\n($d=3$)",
        r"$A_4 = V_4\!\rtimes\!C_3$" + "\n(Popa sq.)",
        r"$M_2\!\otimes\!I_2,\,I_2\!\otimes\!M_2$" + "\n(Popa sq.)",
        r"$A_4: C_3^a+C_3^b$" + "\n(non-comm.)",
        r"$S_3: H_1+H_2$" + "\n(non-comm.)",
        r"Cartan $d=3$" + "\n(unass. $0^+$)",
        r"Cartan $d=3$" + "\n(Bell $0^+$)",
        r"$M_2\!\otimes\!I_2$ twist" + "\n(Bell $0^+$)",
        r"Cartan $d=7$" + "\n(Bell $0^+$)",
    ]
    vals = [5/6, 5/12, 3/8, 0.109612, 0.0, -1/6, -1/4, -3/8, -15/28]
    colors = ["#1b5e20", "#0277bd", "#0288d1", "#455a64", "#78909c", "#e65100", "#c62828", "#8e24aa", "#4a148c"]
    xs = np.arange(len(labels))
    bars = ax2.bar(xs, vals, color=colors, width=0.66, edgecolor="#222222", linewidth=0.6)
    ax2.axhline(0.0, color="#222222", lw=0.9)
    ax2.axhline(-0.5, color="#8b0000", lw=0.9, ls=":")

    for bar, v in zip(bars, vals):
        yoff = 0.025 if v >= 0 else -0.055
        ax2.text(bar.get_x() + bar.get_width() / 2.0, v + yoff, f"{v:+.3f}", ha="center", va="bottom" if v >= 0 else "top", fontsize=7.0, fontweight="bold")

    ax2.set_xticks(xs)
    ax2.set_xticklabels(labels, fontsize=6.6, rotation=22, ha="right")
    ax2.set_ylabel(r"Curvature $\kappa_{\mathrm{BE}}$ ($p = 1/2$)", fontsize=10)
    ax2.set_title(r"(b) Structural Landscape: Popa Squares vs Non-Commuting Frustration", fontsize=10.2, pad=8)
    ax2.set_ylim(-0.64, 0.98)
    ax2.grid(True, axis="y", ls="--", alpha=0.25)

    plt.tight_layout()
    out_pdf = os.path.join(OUT_DIR, "fig2_popa_vs_noncommuting.pdf")
    fig.savefig(out_pdf, format="pdf", bbox_inches="tight")
    plt.close(fig)
    print("Wrote", out_pdf)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
