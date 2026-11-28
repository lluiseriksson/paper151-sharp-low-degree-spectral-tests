# Paper 151: Sharp BBP-Outlier Degree–Noise Phase Transitions, Exact Chebyshev–OU Projector Drift Laws, Bounded-Advantage KL Contiguity, and Universal Dyson $\beta$-Ensemble Residual Theory

**Author:** Lluis Eriksson (Independent Researcher, ORCID: [0009-0006-7494-9040](https://orcid.org/0009-0006-7494-9040))  
**Date:** November 28, 2026  
**Repository:** `https://github.com/lluiseriksson/paper151-sharp-low-degree-spectral-tests` (`v1.0.1`)  
**Licenses:** MIT (code, Lean 4 proofs, tests, scripts) / CC-BY-4.0 (manuscript & figures)

Advancing beyond Chen and Li (`arXiv:2611.34728v1`), this repository contains the complete self-contained LaTeX manuscript, 20 constructive Lean 4.36.0 formal proofs, 16 AST-audited zero-float exact-$\mathbb{Z}/\mathbb{Q}$ SHA-256 certificates, 66 adversarial `pytest` checks, and 3 publication-quality 300-DPI figures establishing four sharp theorems on BBP-outlier / edge-elimination spectral tests, Chebyshev–OU projector drift, bounded-advantage KL contiguity, and universal Dyson $\beta$-ensemble spectral residuals.

## Core Theorems

1. **Theorem 1 (Sharp BBP-Outlier / Edge-Elimination Phase Transition at $D^*(T) = \frac{2}{T}\log n$ and Subordination–Bernstein Duality):**
   - Exact Subordination–Bernstein geometric duality $r^{-1}\Gamma_0 = \mathcal{E}_{e^{T/2}}^+$ with vertices $\pm 2\cosh(T/2)$ and Pastur BBP outlier map $\Xi_r(r(\rho+\rho^{-1})) = r\rho + (r\rho)^{-1} > 2$ for $\rho > e^{T/2}$.
   - Sharp BBP-outlier impossibility below $\frac{2}{T}\log n$: for every $\varepsilon \in (0,1)$, $\rho = e^{(1+\varepsilon)T/2}$, $D_n = \lfloor \frac{2}{(1+2\varepsilon)T}\log n \rfloor$, Banach contraction on the Chebyshev moment map yields an $O(n)$-invariant law $P_n$ with $\mathrm{Adv}_{\le D_n}(Q_n, P_n) = 0$ identically while $\lambda_{\max}(\mathcal{U}_T P_n) \xrightarrow{\mathbb{P}} 2\cosh(\frac{\varepsilon T}{2}) > 2$, proving the universal lower bound $C(T) \ge 2/T$ on Chen–Li Theorem 1.1 & Corollary 1.5.
   - Matching Chebyshev-square operator-norm edge elimination $P_n\{\|X\|_{\mathrm{op}} \ge 2\cosh(\frac{1+\varepsilon}{2}T)\} \le 4n^{-M}$ for $D_n \ge 2\lceil \frac{(M+1)\log n}{(1+\varepsilon)T}\rceil$, plus the explicit $n=6$ degree-5 Prouhet–Tarry–Escott separation witness ($5^6 \Delta p_6 = 604800$). (Tightening Chen–Li's full-spectrum total-variation upper bound down to $C(T) = 2/T + \delta$ remains open.)
2. **Theorem 2 (Exact Chebyshev–OU Projector Drift Law, Sharp $T\log(1/T)$ vs $T^{1/3}$ Dichotomy, and Cubic Improvement of $T_0$):**
   - Exact asymptotic drift $\frac{1}{n}\|\Pi_k(H_T)-\Pi_k(X_0)\|_F^2 \xrightarrow{L^1,\mathbb{P}} \mathcal{D}(\alpha, T) := 2\sum_{m=1}^\infty (1 - e^{-mT/2}) c_m(\alpha)^2$ via Biane subordination $\mathbb{E}_{\mathrm{free}}[G(s_T;u)\mid s_0] = G(s_0; r u)$ and operator sandwiching, with closed form for $\alpha=1/2$ and $\sum_{j=0}^\infty c_{2j+1}(1/2)^2 = 1/4$.
   - Sharp dichotomy $\mathcal{D}(\alpha, T) = 2\rho_{\mathrm{sc}}(E_\alpha)^2 T\log(1/T) + O_\alpha(T)$ vs worst-case Frobenius ball $\Theta_\alpha(T^{1/3})$ via eigenpair swapping.
   - Cubic improvement of the polynomial-time noise threshold $T_0$ in Chen–Li Proposition 7.4 / Theorem 1.4(b) from $O(\varepsilon^3\eta^3\tau^6)$ to $\Omega_\alpha(\frac{\varepsilon\eta\tau^2}{\log(1/(\varepsilon\eta\tau^2))})$, plus large-noise decay $2\alpha(1-\alpha)-\mathcal{D}(\alpha,T) = 2c_1(\alpha)^2 e^{-T/2} + 2c_2(\alpha)^2 e^{-T} + O(e^{-3T/2})$.
3. **Theorem 3 (Bounded Low-Degree Advantage Implies Finite Symmetric KL, Mutual Contiguity, Impossibility of Strong Spectral Detection, and Exponential Large-Noise Decay):**
   - For any $T > 0$ and $B \ge 0$, $D_n \ge C(T)\log n$ and $\mathrm{Adv}_{\le D_n}(Q_n, P_n) \le B$ yield finite symmetric KL $\le \mathcal{E}(B, T)$ decaying as $C_1(1+B)e^{-T}$ for $T \ge 3/2$, mutual contiguity $\mathrm{Spec}(\mathcal{U}_T P_n) \triangleleft\triangleright \mathrm{Spec}(Q_n)$, Bretagnolle–Huber bound $\limsup d_{\mathrm{TV}} \le \sqrt{1 - e^{-\mathcal{E}(B,T)}} < 1$, and orthogonally-invariant / additive-Gaussian corollaries.
4. **Theorem 4 (Universal Dyson $\beta$-Ensemble Extension for $\beta \in \{1, 2, 4\}$ and Exact Finite-$n$ Fourth-Moment Spectral Residual Law):**
   - $\beta$-Gaussian entropy smoothing $\le \frac{\beta n e^{-s}}{4(1-e^{-s})} W_2^2(\mu,\nu)$, exact $\beta$-planted residual $\frac{s}{\beta n}\chi^2_{\beta k(n-k)}$, exact finite-$n$ null residual mean $\frac{\beta k(n-k)}{(n-1)(\beta n+2)}\mathrm{Tr}(\mathring{A}^2)$, exact finite-$n$ fourth-moment variance identity with $S_3$ cancellation and $O(1/n)$ variance collapse on balanced involutions, and explicit linear-in-$\beta$ Bakry–Émery concentration $\mathbb{P}(L(A,\Pi)^2 \le (1-\delta)\mu_{n,k}^{(\beta)}) \le 2\exp(-c_\delta \beta k(n-k))$ giving single-eigenvector list-search capacity up to $\exp(c'_T \beta(n-1))$ and relabeling-invariant subspace threshold $\min(k,n-k) \ge \frac{C_T}{\beta}\log n$.

## Repository Layout

- `lean/LowDegreeSpectralTests.lean` — 20 constructive Lean 4.36.0 theorems (`thm01`..`thm20`), 0 external imports, 0 `sorry`, 0 `grind`, 0 `native_decide`, 0 `Classical.choice`, 0 warnings.
- `verification/verify_low_degree_spectral.py` — Pure stdlib zero-float AST-audited verifier emitting 16 canonical SHA-256 certificates (`C01`..`C16`) and deterministic `MANIFEST SHA-256: 64841ef157e4e4c7b28ec3bf14241f251732c7ecc192530dec26c223434f6984`.
- `tests/test_adversarial.py` — 66 adversarial `pytest` checks covering positive certificates, boundary tightness, tamper rejection, and negative controls.
- `scripts/generate_figures.py` — Generates the 3 publication-grade 300-DPI PNG figures in `paper/figures/`.
- `paper/main.tex`, `paper/references.bib`, `paper/main.pdf` — Self-contained LaTeX manuscript and compiled PDF.
- `airr_metadata_paper151.json` — AIRR.SCIENCE submission metadata.

## Reproducibility Commands

```bash
lean -DwarningAsError=true lean/LowDegreeSpectralTests.lean
python verification/verify_low_degree_spectral.py
pytest -q tests/test_adversarial.py
python scripts/generate_figures.py
pdflatex -interaction=nonstopmode -output-directory=paper paper/main.tex
bibtex paper/main
pdflatex -interaction=nonstopmode -output-directory=paper paper/main.tex
pdflatex -interaction=nonstopmode -output-directory=paper paper/main.tex
```
