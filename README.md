# Universal Negative Curvature Jumps, Popa Commuting-Square Protection, and Exact 3/2-Ancilla Amplification for Sums of Quantum Conditional Expectations

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**AIRR Record:** `ARR-2026-19FNZZM8CH9RBRVW` (`v1`) — [https://airr.science/papers/ARR-2026-19FNZZM8CH9RBRVW/](https://airr.science/papers/ARR-2026-19FNZZM8CH9RBRVW/)  
**License:** MIT

## Main Results

1. **Popa Commuting-Square Curvature Protection (Theorem 3.1):** For any Popa commuting square of tracial conditional expectations $\mathcal{E}_1\mathcal{E}_2 = \mathcal{E}_2\mathcal{E}_1 = \mathcal{E}_0$ on an arbitrary (possibly infinite-dimensional) tracial von Neumann algebra $(\mathcal{M},\tau)$, the Bakry–Émery cross-curvature operator obeys the exact identity
   $$\mathcal{C}_{12}(X,X) = \frac{1}{2}\big(\mathcal{E}_0 + \mathcal{E}_1 + \mathcal{E}_2 + \mathrm{id}\big)(X_\perp^* X_\perp) \ge 0,$$
   yielding $\kappa_{\mathrm{BE}}^{\mathrm{cb}}(p(\mathcal{E}_1-\mathrm{id}) + (1-p)(\mathcal{E}_2-\mathrm{id})) \ge \min(p\kappa_1, (1-p)\kappa_2) > 0$, with exact attainment for MUB Cartan pairs ($\min(p,1-p)(\frac{1}{2}+\frac{1}{d})$), commuting tensor factors ($M_n\otimes I_m$, $I_n\otimes M_m$), and the normal-subgroup square $A_4 = V_4 \rtimes C_3 \cong 2T/\{\pm 1\}$ ($\frac{5}{12}$ at $p=\frac{1}{2}$).
2. **Universal $-1$ Curvature-Jump Law & Dimensional Dichotomy (Theorems 4.1–4.2):** Breaking commutativity via any smooth unitary twist $\mathcal{E}_\theta = \mathrm{Ad}_{e^{i\theta H}}\circ\mathcal{E}_0\circ\mathrm{Ad}_{e^{-i\theta H}}$ shifts the curvature ratio at $\theta=0^+$ by exactly $-1$, independently of $p \in (0,1)$:
   $$\frac{1}{2}+\frac{1}{1+R(\rho,Y)} \;\longrightarrow\; -\frac{1}{2}+\frac{1}{1+R(\rho,Y)}.$$
   For Cartan pinchings $\mathbb{C}^d \subset M_d(\mathbb{C})$, $d=2$ stays strictly positive ($\kappa_{\mathrm{BE}} = \lambda_1 > 0$), whereas every $d \ge 3$ jumps discontinuously to at most $-\frac{d-2}{2d} < 0$.
3. **Exact $\frac{3}{2}$-Ancilla Amplification & Breaking the $-\frac{1}{2}$ Floor at $d \ge 7$ (Theorem 5.1):** Coupling the $O(1)$ kernel $\ker(\Gamma_1^{(0)}(\cdot)|\Omega_d\rangle)$ on $|\Omega_d\rangle \in \mathbb{C}^d \otimes \mathbb{C}^d$ proves via an exact universal two-square SOS identity that for every $d \ge 2$ and $p \in (0,1)$,
   $$\lim_{\theta\to 0^+} \kappa_{\mathrm{BE}}^{\mathrm{cb}}(\mathcal{L}_{p,\theta}) \le -\frac{3(d-2)}{4d} = \frac{3}{2}\left(-\frac{d-2}{2d}\right),$$
   hitting $-\frac{1}{2}$ at $d=6$ and strictly breaking below $-\frac{1}{2}$ for all $d \ge 7$ ($-\frac{15}{28}$ at $d=7$, approaching $-\frac{3}{4}$).
4. **Zero-Float Certified Negative Unassisted Carlen–Maas Curvature (Theorem 6.1):** For the rational Cayley orthogonal rotation $U_{1/20} \in SO(3,\mathbb{Q})$ and full-rank state $\rho = \frac{3}{4}|v\rangle\langle v| + \frac{1}{12}I_3$ (eigenvalue ratio $10$), exact Daleckii–Krein Fréchet differentiation proves $\kappa_{\mathrm{CM}}(\mathcal{L}_{1/2, U_{1/20}}) < -\frac{1}{25} < 0$ despite strictly positive spectral gap and CMLSI.

## Repository Contents & Reproducibility

- `lean/CondExpCurvatureJump.lean` — Standalone `Init`-only Lean 4.36.0 formalization (`lean -DwarningAsError=true`, `0 sorry`, `0 warnings`).
- `verify/verify_zero_float.py` — AST-audited zero-float exact rational certifier (`ZERO_FLOAT_AST_CLEAN`, 6 exact matrix certificates `cert_1..cert_6`, deterministic `verify/c10_exact_certificate.json`, `master_sha256: 483f59cef152ab660f72d676edf4814b41910114d0a911a3a753b0198ed22f42`).
- `tests/test_verify.py` — Automated `pytest` verification and determinism test suite.
- `paper/paper.tex`, `paper/gen_figures.py`, `paper/ARR-2026-19FNZZM8CH9RBRVW-v1.pdf` — Manuscript sources, Type-42 vector figures, and stamped publication PDF.

### Quick Verification

```bash
python verify/verify_zero_float.py
pytest -q
lean -DwarningAsError=true lean/CondExpCurvatureJump.lean
```
