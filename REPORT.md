# FORM-20742: Complete Resolution of Open Problems 1 and 2 from Kashuri & Liko (JMI, 2016)

- **Catalog ID:** `FORM-20742`
- **Source Paper:** Artion Kashuri and Rozana Liko, *Some new results of two open problems related to integral inequalities*, Journal of Mathematical Inequalities **10**(3) (2016), 877–883. DOI: `https://doi.org/10.7153/jmi-10-70`
- **Status:** `STATUS: SOLVED_COMPLETE` (strictly disjoint from and strictly generalizing PR `#3051`)

---

## 1. Strict Disjointness from Existing PR `#3051`

Existing open PR `#3051` (`[FORM-20742] Correct the exponent range for the unit-interval case`) is a specification audit restricted to the single specialization $a = 0$, $b = 1$, $\alpha = \beta = 1$, $\lambda \ge 1$ of Theorem 2.1 Case 2 (showing $1 \le \lambda \le 2$ holds and $\lambda > 2$ fails via $f(t) = c$, specifically $f = 10, \lambda = 4$).

The present resolution is **strictly disjoint** from PR `#3051` and completely resolves **both** open problems posed on p. 878 of `10.7153/jmi-10-70`:

1. **Open Problem 1 (eq. 1.4, p. 878):** Exact necessary and sufficient characterization for **all** intervals $[a, b]$ ($a < b$), **all** positive exponents $\alpha, \beta > 0$ (formalized in Lean 4 for all $\alpha, \beta \in \mathbb{N}^+$), and **all** real/rational exponents $\lambda \in \mathbb{R}$ (including $\lambda < 1$, $\lambda = 1$, and $\lambda > 1$, formalized in Lean 4 for all $\lambda = p/q \in \mathbb{Q}$).
2. **Refutation of Kashuri & Liko Theorem 2.1 Case 1 ($\beta > 1$) even inside the sharp exponent range $\lambda \in (1, 1 + \alpha/\beta]$:** We prove that Theorem 2.1 Case 1's interval threshold $\frac{(b-a)^{\alpha+2}}{\alpha+2} \le 1$ is **false** even when $\lambda \le 1 + \alpha/\beta$ (explicit exact rational witness: $a = 0, b = 7/5, \alpha = 2, \beta = 2, \lambda = 2 = 1 + \alpha/\beta, f(x) = x$).
3. **Open Problem 2 (eq. 1.5, p. 878):** Exact universal necessary and sufficient characterization for **all** intervals $[a, b]$ ($a < b$) and **all** exponents $(\delta, \lambda) \in \mathbb{R}^2$ (formalized in Lean 4 for all $(\delta, \lambda) \in \mathbb{Q}^2$), together with a self-contained first-principles proof of Theorem 1.2 (Liu–Ngo–Huy, 2009) via Chebyshev's integral inequality.

---

## 2. Literature Audit (through December 2026)

A citation and literature audit via OpenAlex (`W2548273245`) and web search confirmed that `10.7153/jmi-10-70` has only one recorded citation (a 2018 preprint On Qi Type Integral Inequalities, Zenodo `3974616`) and no published corrigendum or complete necessary-and-sufficient characterization of Open Problem 1 (general $[a, b], \alpha, \beta, \lambda \in \mathbb{R}$, including the refutation of Theorem 2.1 Case 1's interval threshold) or Open Problem 2 (universal characterization $\delta = \lambda \ge 1$).

---

## 3. Exact Mathematical Results

### Theorem A — Complete Characterization of Open Problem 1 (eq. 1.4)

Let $a < b$, $L = b - a > 0$, $\alpha > 0$, $\beta > 0$, $\lambda \in \mathbb{R}$, and define

$$C(a, b, \alpha, \beta) := \frac{(b - a)^{\alpha + \beta + 1}}{\alpha + \beta + 1}.$$

Then the integral inequality

$$\int\sb a^b f^{\alpha + \beta}(x)\,dx \ge \left(\int\sb a^b (x - a)^\alpha f^\beta(x)\,dx\right)^\lambda$$

holds for every continuous $f : [a, b] \to [0, \infty)$ satisfying the tail condition

$$\int\sb x^b f^{\min\{1, \beta\}}(t)\,dt \ge \int\sb x^b (t - a)^{\min\{1, \beta\}}\,dt \qquad (\forall x \in [a, b])$$

**if and only if**

$$\lambda \le 1 + \frac{\alpha}{\beta} \qquad \text{and} \qquad C(a, b, \alpha, \beta)^{\lambda - 1} \le 1,$$

equivalently:
- $\lambda = 1$ (no restriction on $C$), OR
- $1 < \lambda \le 1 + \frac{\alpha}{\beta}$ and $C(a, b, \alpha, \beta) \le 1$, OR
- $\lambda < 1$ and $C(a, b, \alpha, \beta) \ge 1$.

**Proof outline:**
- **Core bounds:** Setting $I = \int\sb a^b f^{\alpha+\beta}$ and $J = \int\sb a^b (x-a)^\alpha f^\beta$, convexity of $y \mapsto y^r$ ($r > 1$) combined with discrete Abel summation (summation by parts) on the tail condition yields $I \ge C$ and $J \ge C$. Weighted AM-GM (Young's inequality) $(\alpha+\beta) r^\alpha (x-a)^\alpha f^\beta \le \alpha r^{\alpha+\beta}(x-a)^{\alpha+\beta} + \beta f^{\alpha+\beta}$ yields at $r = 1$ that $J \le \frac{\alpha}{\alpha+\beta} C + \frac{\beta}{\alpha+\beta} I \le I$ (self-contained proof of Theorem 1.1), and optimizing over $r > 0$ via bisection yields Hölder's inequality $J^{\alpha+\beta} \le C^\alpha I^\beta$.
- **Sufficiency:**
  - For $\lambda = 1$: $I \ge J$.
  - For $1 < \lambda \le 1 + \frac{\alpha}{\beta}$ and $C \le 1$: $J^{\alpha+\beta} \le C^\alpha I^\beta \le I^\beta$, and interpolating between $J \le I$ and $J^{\alpha+\beta} \le I^\beta$ yields $I \ge J^\lambda$.
  - For $\lambda < 1$ and $C \ge 1$: $J \ge C \ge 1 \implies J^\lambda \le J \le I$.
- **Necessity:** For any $c \ge 1$, the admissible linear function $f(x) = c(x - a)$ has $I = c^{\alpha+\beta} C$ and $J = c^\beta C$, so $I \ge J^\lambda \iff c^{\alpha+\beta-\beta\lambda} \ge C^{\lambda - 1}$. Taking $c = 1$ forces $C^{\lambda - 1} \le 1$, and letting $c \to \infty$ forces $\lambda \le 1 + \frac{\alpha}{\beta}$.

### Theorem B — Refutation of Kashuri & Liko Theorem 2.1 Case 1 Even at Valid $\lambda = 1 + \alpha/\beta$

Theorem 2.1 Case 1 (p. 878) claims that for $\beta > 1$ and $\alpha > 0$, the condition $\frac{(b-a)^{\alpha+2}}{\alpha+2} \le 1$ implies (1.4) for all $\lambda \ge 1$. This is false even inside the sharp exponent range $\lambda \in (1, 1 + \alpha/\beta]$:
- Take $a = 0$, $b = \frac{7}{5}$, $\alpha = 2$, $\beta = 2$, $\lambda = 2 = 1 + \frac{\alpha}{\beta}$, and $f(x) = x$.
- $\beta = 2 > 1$, $\alpha = 2 > 0$, and $\frac{(b-a)^{\alpha+2}}{\alpha+2} = \frac{(7/5)^4}{4} = \frac{2401}{2500} \le 1$ holds.
- The tail hypothesis holds with equality for all $x \in [0, 7/5]$.
- Yet $I = \int\sb 0^{7/5} x^4\,dx = \frac{16807}{15625} < \left(\frac{16807}{15625}\right)^2 = \frac{282475249}{244140625} = J^2$.

### Theorem C — Complete Universal Characterization of Open Problem 2 (eq. 1.5)

Let $a < b$ and $(\delta, \lambda) \in \mathbb{R}^2$. Inequality (1.5),

$$\frac{\int\sb a^b f(x)\,dx}{\int\sb a^b h(x)\,dx} \ge \frac{\left(\int\sb a^b \varphi(f(x))g(x)\,dx\right)^\delta}{\left(\int\sb a^b \varphi(h(x))g(x)\,dx\right)^\lambda},$$

holds universally for all admissible $(f, g, h, \varphi)$ (positive continuous $f, g, h$ on $[a, b]$ with $f \le h$, $f/h$ decreasing, $f, g$ increasing; convex $\varphi$ with $\varphi(0) = 0$ and $\varphi > 0$ on $(0, \infty)$) **if and only if**

$$\delta = \lambda \ge 1.$$

**Proof outline:**
- **Sufficiency:** Convexity with $\varphi(0) = 0$ implies $t \mapsto \varphi(t)/t$ is increasing on $(0, \infty)$, so $w(x) = \frac{\varphi(f(x))}{f(x)} g(x)$ is increasing and $\varphi(h(x)) g(x) \ge h(x) w(x)$. Chebyshev's integral inequality for decreasing $p = f/h$ and increasing $q = w$ with weight $h > 0$ yields $(\int f)(\int \varphi(h) g) \ge (\int h)(\int \varphi(f) g)$ (Theorem 1.2). Since $0 < A \le B$ where $A = \int \varphi(f) g$ and $B = \int \varphi(h) g$, for $\delta = \lambda \ge 1$ we have $(A/B)^\delta \le A/B \le (\int f)/(\int h)$.
- **Necessity:** Constant functions $f = h = 1, g = \kappa > 0, \varphi(t) = t$ give $1 \ge (\kappa(b-a))^{\delta-\lambda}$ for all $\kappa > 0$, forcing $\delta = \lambda$. Then $f = 1, h = 2, g = \frac{1}{b-a}, \varphi(t) = t$ give $\frac{1}{2} \ge \left(\frac{1}{2}\right)^\delta$, forcing $\delta \ge 1$.

---

## 4. Verification Summary

### Standalone Pure Lean 4 Formalization (`Form20742IntegralInequalities.lean`)
- **Compiler:** Lean `v4.36.0`, `Init`-only, zero external imports, zero custom axioms, zero macros/elab.
- **Line count:** 4,304 lines.
- **First-principles construction:**
  - Exact rationals `Q` (quotient construction, full ordered field + Archimedean property).
  - Cauchy reals `R` (quotient of rational Cauchy sequences, full ordered field + Archimedean property + powers + bisection).
  - Genuine $\varepsilon$-$\delta$ tagged-partition Riemann integration `HasRiemannIntegral` (uniqueness, linearity, monotonicity, interval additivity, exact power integral $\int\sb a^b (x-a)^k\,dx = \frac{(b-a)^{k+1}}{k+1}$).
  - First-principles proofs of `pow_convex_bound`, `weighted_am_gm`, `holder_from_am_gm`, `integral_tail_power_ge` (discrete Abel summation), `chebyshev_integral` (discrete Chebyshev double-sum), and `theorem_1_2_from_scratch`.
- **Main verified theorems & axioms (`#print axioms`):**
  - `Form20742.open_problem_1_complete_characterization`: `[propext, Classical.choice, Quot.sound]`
  - `Form20742.refute_kashuri_liko_theorem_2_1_case_1`: `[propext, Classical.choice, Quot.sound]`
  - `Form20742.open_problem_2_complete_characterization`: `[propext, Classical.choice, Quot.sound]`
- **Exit status:** `0` (zero errors, zero warnings).

### Independent Python Verification (`verify_all.py`)
- Stdlib-only (`fractions`, `math`, `random`).
- Verifies Theorem B in exact `Fraction` arithmetic, Theorem A across 200 randomized admissible tests spanning all 3 valid regimes plus 6 necessity witnesses, and Theorem C across 80 nontrivial admissible tests plus exact rational necessity witnesses.
- **Exit status:** `0` (`ALL VERIFICATIONS PASSED.`).
