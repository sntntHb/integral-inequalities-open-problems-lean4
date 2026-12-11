# Complete Resolution of Both Open Problems on Integral Inequalities (`FORM-20742`)

[![unsolved-science PR #4900](https://img.shields.io/badge/unsolved--science-PR%20%234900-blue)](https://github.com/Okidoki9903/unsolved-science/pull/4900)
[![Verify Lean 4](https://github.com/sntntHb/integral-inequalities-open-problems-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/integral-inequalities-open-problems-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25075923.svg)](https://doi.org/10.5281/zenodo.25075923)

This repository contains a complete, machine-verified resolution of **both Open Problem 1 and Open Problem 2** (plus an exact rational refutation of Theorem 2.1 Case 1) from:

> Artion Kashuri and Rozana Liko, *"Some new results of two open problems related to integral inequalities"*, *Journal of Mathematical Inequalities* **10**(3) (2016), 877–883. DOI: `10.7153/jmi-10-70` (Diamond Open Access).

**Scope:** Zero prior solution PRs on `FORM-20742` (PR `#3051` is a `spec_audit` for the unit-interval $\alpha = \beta = 1$ case only).

---

## Main Theorems

1. **Theorem A (`open_problem_1_complete_characterization`):** For any $a < b$, $\alpha, \beta > 0$, $\lambda \in \mathbb{R}$, and $C = \frac{(b-a)^{\alpha+\beta+1}}{\alpha+\beta+1}$, the inequality

   $$\int\sb a^b f^{\alpha+\beta}(x)\,dx \ge \left(\int\sb a^b (x-a)^\alpha f^\beta(x)\,dx\right)^\lambda$$

   holds for all admissible $f \ge 0$ satisfying $\int\sb x^b f^{\min\{1,\beta\}}(t)\,dt \ge \int\sb x^b (t-a)^{\min\{1,\beta\}}\,dt$ ($\forall x \in [a,b]$) **if and only if**

   $$\lambda \le 1 + \frac{\alpha}{\beta} \quad \text{and} \quad C^{\lambda - 1} \le 1.$$

2. **Theorem B (`refute_kashuri_liko_theorem_2_1_case_1`):** Exact rational counterexample to Kashuri & Liko's Theorem 2.1 Case 1 ($\beta > 1$) even at valid $\lambda = 1 + \alpha/\beta$: at $a = 0, b = 7/5, \alpha = 2, \beta = 2, \lambda = 2$, $f(x) = x$, the printed condition $\frac{(b-a)^{\alpha+2}}{\alpha+2} = \frac{2401}{2500} \le 1$ holds, yet $I = \frac{16807}{15625} < \left(\frac{16807}{15625}\right)^2 = J^2$.
3. **Theorem C (`open_problem_2_complete_characterization`):** For any $a < b$ and $(\delta, \lambda) \in \mathbb{R}^2$, the inequality

   $$\frac{\int\sb a^b f(x)\,dx}{\int\sb a^b h(x)\,dx} \ge \frac{\left(\int\sb a^b \varphi(f(x))g(x)\,dx\right)^\delta}{\left(\int\sb a^b \varphi(h(x))g(x)\,dx\right)^\lambda}$$

   holds universally for all admissible $(f, g, h, \varphi)$ **if and only if** $\delta = \lambda \ge 1$.

---

## Files

| File | Description |
| --- | --- |
| [`Form20742IntegralInequalities.lean`](Form20742IntegralInequalities.lean) | Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, 4,304 lines) constructing $\mathbb{Q}$, Cauchy reals $\mathbb{R}$, $\varepsilon$-$\delta$ tagged-partition Riemann integration, Abel summation, weighted AM-GM, Hölder, Chebyshev, and proving Theorems A, B, and C. |
| [`verify_all.py`](verify_all.py) | Portable Python stdlib-only verifier checking Theorem B's exact rational counterexample, 206 configurations for Theorem A, and 80+ configurations plus necessity witnesses for Theorem C. |
| [`REPORT.md`](REPORT.md) | Full technical report: verbatim problem statements, December 2026 literature audit, complete proofs, and Lean 4 theorem map. |

---

## Verification

```bash
elan run leanprover/lean4:v4.36.0 lean Form20742IntegralInequalities.lean
python verify_all.py
```

Both commands exit with code `0`, zero warnings, and `#print axioms` confirms exclusively `[propext, Classical.choice, Quot.sound]`.
