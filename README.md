# Mathoverflow190581

Lean 4 affirmative resolution of [MathOverflow question 190581](https://mathoverflow.net/questions/190581) (posed by Klaus Kröncke, December 12, 2014, with comments by Rbega, Klaus Kröncke, and BS.), constructing $C^\infty$-continuous one-parameter families of pairwise non-isometric conformal Riemannian metrics of identical positive constant scalar curvature and fixed finite positive volume on infinitely many compact connected six-manifolds, accompanied by an AMS LaTeX paper in [`paper/mathoverflow_190581.pdf`](paper/mathoverflow_190581.pdf).

## Main Results

For each integer $m \ge 1$, set $A_m = \bigl(\begin{smallmatrix} m^2 + 1 & m \\ m & 1 \end{smallmatrix}\bigr) \in \mathrm{SL}(2, \mathbb{Z})$, $\varphi_m = (m + \sqrt{m^2 + 4})/2$, $\lambda_m = 2 \log \varphi_m > 0$, $R_{0, m} = \max(25 \pi^2, 5 \lambda_m^2)$, and $r_m = \sqrt{6 / (R_{0, m} + 2 \lambda_m^2)}$. Translating a smooth positive unit-period Schoen–Delaunay solution $u_m$ of $-5 u_m'' + R_{0, m} u_m = R_{0, m} u_m^2$ along the base circle of the compact unimodular solvmanifold product $M_m = \mathrm{Sol}_{A_m} \times S^3(r_m)$ yields conformal metrics $g_{m, t} = u_m(\theta + 1/2 + \beta_m t) g_m^{(0)}$ ($t \in [0, 1]$) distinguished up to diffeomorphism by the strictly decreasing systole of their unique Ricci-extremal flat $T^2$ fiber. All definitions and theorems live in `Mathoverflow190581.lean` (`namespace Mathoverflow190581`):

- `mathoverflow_190581_connected`: constructs a compact, connected, second-countable, Hausdorff and regular smooth six-manifold ($M_1 = \mathrm{Sol}_{A_1} \times S^3$) and a $C^\infty$-continuous family $g : [0, 1] \to \mathrm{SmoothMetric}\;6\;M_1$ in a single conformal class with constant scalar curvature $25 \pi^2$, constant finite positive Riemannian Hausdorff volume, and pairwise non-isometric metrics for all $s \neq t$.
- `mathoverflow_190581_infinite_family`: extends the construction to $M_m = \mathrm{Sol}_{A_m} \times S^3$ with constant scalar curvature $R_{0, m} > 0$ and constant finite positive volume for every integer $m \ge 1$.
- `mathoverflow_190581_monodromy_invariants`: proves $\det(A_m) = 1$, $\mathrm{tr}(A_m) = m^2 + 2$, and $\mathbb{Z}^2 / (A_m - I_2)\mathbb{Z}^2 \cong (\mathbb{Z}/m\mathbb{Z})^2$ of order $m^2$, distinguishing the manifolds $M_m$ up to homotopy equivalence.
- `mathoverflow_190581_nonpos_obstruction`: proves the sharp maximum-principle obstruction for $-\kappa \Delta_g u + R_0 u = c u^q$ ($\kappa > 0$, $q > 1$) when $R_0 \le 0$ on compact manifolds and for $1$-periodic $C^2$ profiles on $\mathbb{R}$.

## Repository Layout

- `Mathoverflow190581.lean` — complete formalization (`leanprover/lean4:v4.35.0-rc2` with Mathlib).
- `Challenge.lean`, `Solution.lean`, `comparator.json` — statement-only challenge module, solution entry point, and `comparator` configuration for all four exported theorems.
- `formalization.yaml` — project metadata and alignment between `paper/mathoverflow_190581.tex` and `Mathoverflow190581.lean`.
- `paper/mathoverflow_190581.tex`, `paper/mathoverflow_190581.pdf` — companion mathematical paper.

## Verification

```sh
lake exe cache get
lake build
```

All exported theorems depend only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`, with no `sorry`, `decide`, `native_decide`, or `maxHeartbeats` overrides.

## License

Apache-2.0 (see `LICENSE`).
