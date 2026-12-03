# Fields of Formal-Rational Functions on Standard and Lacunary Formal Thickenings of the Projective Line (MathOverflow 511466)

This repository provides a complete, self-contained, characteristic-free Lean 4 resolution of all three questions in [MathOverflow question 511466](https://mathoverflow.net/questions/511466) (posed by Timofey on May 20, 2026), together with the companion 18-page AMS paper in [`paper/mathoverflow_511466.pdf`](paper/mathoverflow_511466.pdf) ([LaTeX source](paper/mathoverflow_511466.tex)).

## Main Results

Let $k$ be any field, $B = k[x][[t]]$ the formal chart ring, and $A = k[x, x^{-1}][[t]]$ the formal overlap ring. For a $k$-algebra automorphism $\varphi$ of $A$, let $\mathcal{M}(\mathfrak{X}_\varphi)$ denote the field of fractions $f / g \in \mathrm{Frac}(B)$ ($g \ne 0$) whose pullback $\varphi(f) / \varphi(g)$ lies in $\mathrm{Frac}(B)$:

1. **Overlap substitution automorphisms** (`overlap_subst_aut`): every pair $u, w \in A$ with $u \equiv x^{-1} \pmod{t}$ and $w \equiv x^s t \pmod{t^2}$ ($s \in \mathbb{Z}$) determines a unique $(t)$-adically continuous $k$-algebra automorphism $\varphi$ of $A$ with $\varphi(x) = u$ and $\varphi(t) = w$.
2. **Weighted standard thickenings and sharp normal-bundle dichotomy** (`standard_thickening_rational`, `nonpositive_degree_dichotomy`): for $\varphi_{1, d}(x) = x^{-1}$, $\varphi_{1, d}(t) = t x^{-d}$, every $d \ge 1$ yields global formal functions $H^0 = k$ and $\mathcal{M}(\mathfrak{X}_{\varphi_{1, d}}) = k(x, t)$ (answering Question 1 at $d = 1$); $d = 0$ yields $\mathrm{Frac}(k[[t]][x]) \supsetneq k(x, t)$; and every $d = -m \le -1$ yields global formal functions $\{\sum_{n \ge 0} f_n(x) t^n : \deg_x f_n \le m n\} \not\subseteq k(x, t)$.
3. **Formal Weierstrass preparation and one-sided formal GAGA descent** (`weierstrass_preparation_chart`, `formal_gaga_polynomial_recurrence`): every nonzero $g \in B$ admits a unit multiple $u g = t^r P$ with monic degree-$d$ constant term and uniform $x$-degree bound $d$, descending one-sided $\varphi$-compatibility from $k[[t]]$ to a finite $k[t]$-linear recurrence among the $x^{-j}$-coefficient polynomials.
4. **Multi-parameter lacunary wild thickenings in arbitrary characteristic** (`wild_family_constant`, `mathoverflow_511466`): for all integers $m \ge 1$ and $2 \le a < b$, the $\mathcal{O}_{\mathbb{P}^1}(1)$ transition $\varphi_{m, a, b}(x) = x^{-1} + \sum_{j \ge m} t^{j^a} x^{-j}$, $\varphi_{m, a, b}(t) = t x^{-1} + \sum_{j \ge \max(m, 2)} t^{j^b} x^{-j}$ satisfies $\mathcal{M}(\mathfrak{X}_{\varphi_{m, a, b}}) = k$ over every field $k$ (answering Question 2 at $(1, 2, 3)$, where $\varphi_{1, 2, 3}(t) = \sum_{j \ge 1} t^{j^3} x^{-j}$, and Question 3).
5. **Infinitely many pairwise chart-inequivalent wild thickenings** (`wild_family_infinitely_many_nonisomorphic`): the transitions $\Phi_r = \varphi_{r + 3, 2, 3}$ ($r \ge 0$) glue $\mathbb{P}^1_k$ with normal bundle $\mathcal{O}_{\mathbb{P}^1}(1)$, satisfy $\mathcal{M}(\mathfrak{X}_{\Phi_r}) = k$, agree with $\varphi_1$ modulo $t^{(r + 3)^2}$, are obstructed against $\varphi_1$ modulo $t^{(r + 3)^2 + 1}$, and are pairwise inequivalent under all $(t)$-preserving chart automorphisms (including chart reversal).

## Repository Layout

- `Mathoverflow511466.lean` (8,791 lines): Complete, self-contained formalization (namespace `Mathoverflow511466`, 23 public definitions and 8 exported theorems, 3 Mathlib imports) with zero `sorry`, zero `decide` or `native_decide`, zero heartbeat overrides, and exclusively standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `Challenge.lean` (295 lines), `Solution.lean` (3 lines), `comparator.json`: Challenge/solution interface verifying all 8 exported theorems via [`leanprover/comparator`](https://github.com/leanprover/comparator).
- `paper/mathoverflow_511466.tex`, `paper/mathoverflow_511466.pdf`: Self-contained 18-page AMS paper aligned declaration-by-declaration with `Mathoverflow511466.lean`.
- `formalization.yaml`: Machine-readable project and theorem-alignment metadata (`v0.4` schema).

## Building and Verification

Using [elan](https://github.com/leanprover/elan) with the pinned toolchain in `lean-toolchain` (`leanprover/lean4:v4.35.0-rc2`):

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the [Apache License, Version 2.0](LICENSE).
