module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

namespace Mathoverflow511466

section PublicDefinitions

variable (k : Type*) [Field k]

/-- The formal affine chart algebra `k[x][[t]]`. -/
abbrev Chart : Type _ := PowerSeries (Polynomial k)

/-- The formal overlap algebra `k[x, x^{-1}][[t]]`. -/
abbrev Overlap : Type _ := PowerSeries (LaurentPolynomial k)

/-- The canonical inclusion `k[x][[t]] →+* k[x, x^{-1}][[t]]`. -/
noncomputable def toOverlap : Chart k →+* Overlap k :=
  PowerSeries.map (algebraMap (Polynomial k) (LaurentPolynomial k))

/-- The canonical embedding `k[x][t] →+* k[x][[t]]`. -/
noncomputable def polynomialInChart : Polynomial (Polynomial k) →+* Chart k :=
  Polynomial.eval₂RingHom PowerSeries.C PowerSeries.X

/-- The Laurent coordinate `x` in the overlap algebra `k[x, x^{-1}][[t]]`. -/
noncomputable def coordinateX : Overlap k :=
  PowerSeries.C (LaurentPolynomial.T 1)

/-- The inverse Laurent coordinate `x^{-1}` in the overlap algebra `k[x, x^{-1}][[t]]`. -/
noncomputable def inverseX : Overlap k :=
  PowerSeries.C (LaurentPolynomial.T (-1))

/-- The lacunary overlap series `∑_{j ≥ 1} t^{j^d} x^{-j}`. -/
noncomputable def sparseSeries (d : ℕ) : Overlap k :=
  PowerSeries.mk fun n =>
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j => 0 < j ∧ j ^ d = n),
      LaurentPolynomial.T (-(j : ℤ))

/-- The tail lacunary overlap series `∑_{j ≥ m} t^{j^d} x^{-j}`. -/
noncomputable def tailSparseSeries (m d : ℕ) : Overlap k :=
  PowerSeries.mk fun n =>
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j => m ≤ j ∧ j ^ d = n),
      LaurentPolynomial.T (-(j : ℤ))

/-- The `x`-image `x^{-1} + ∑_{j ≥ m} t^{j^a} x^{-j}` of the wild transition `φ_{m, a, b}`. -/
noncomputable def wildX (m a : ℕ) : Overlap k :=
  inverseX k + tailSparseSeries k m a

/-- The `t`-image `t x^{-1} + ∑_{j ≥ max m 2} t^{j^b} x^{-j}` of `φ_{m, a, b}`. -/
noncomputable def wildT (m b : ℕ) : Overlap k :=
  PowerSeries.X * inverseX k + tailSparseSeries k (max m 2) b

/-- Compatibility of a chart fraction `f / g` across the overlap transition `φ`, defining
membership in the field of formal-rational functions on the glued formal scheme. -/
def Compatible (φ : Overlap k ≃ₐ[k] Overlap k) (f g : Chart k) : Prop :=
  ∃ f' g' : Chart k, g' ≠ 0 ∧
    φ (toOverlap k f) * toOverlap k g' = toOverlap k f' * φ (toOverlap k g)

/-- Global formal regularity of a chart series `f ∈ k[x][[t]]` across `φ`. -/
def IsGlobalRegular (φ : Overlap k ≃ₐ[k] Overlap k) (f : Chart k) : Prop :=
  ∃ f' : Chart k, φ (toOverlap k f) = toOverlap k f'

/-- Membership of `f / g` in the rational function field `k(x, t)`. -/
def IsRational (f g : Chart k) : Prop :=
  ∃ p q : Polynomial (Polynomial k), q ≠ 0 ∧
    f * polynomialInChart k q = polynomialInChart k p * g

/-- Uniform boundedness of the `x`-degrees of the `t`-coefficients of a chart series, cutting out
the subring `k[[t]][x] ⊂ k[x][[t]]`. -/
def HasBoundedXDegree (P : Chart k) : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, (PowerSeries.coeff n P).natDegree ≤ D

/-- Membership of `f / g` in `Frac(k[[t]][x]) = k((t))(x)`. -/
def IsXDegreeRational (f g : Chart k) : Prop :=
  ∃ P Q : Chart k, Q ≠ 0 ∧ HasBoundedXDegree k P ∧ HasBoundedXDegree k Q ∧ f * Q = P * g

/-- Membership of `f / g` in the constant field `k`. -/
def IsConstant (f g : Chart k) : Prop :=
  ∃ c : k, f = algebraMap k (Chart k) c * g

/-- The condition that `φ` glues the reduced projective line with normal bundle `O(1)`. -/
def GluesLine (φ : Overlap k ≃ₐ[k] Overlap k) : Prop :=
  PowerSeries.constantCoeff (φ (coordinateX k)) = LaurentPolynomial.T (-1) ∧
  PowerSeries.constantCoeff (φ PowerSeries.X) = 0 ∧
  PowerSeries.coeff 1 (φ PowerSeries.X) = LaurentPolynomial.T (-1)

/-- Continuity of an overlap `k`-algebra map with respect to the `(t)`-adic filtration. -/
def IsTAdicContinuous (φ : Overlap k →ₐ[k] Overlap k) : Prop :=
  ∀ N : ℕ, ∀ S₁ S₂ : Overlap k,
    (∀ n < N, PowerSeries.coeff n S₁ = PowerSeries.coeff n S₂) →
    ∀ n < N, PowerSeries.coeff n (φ S₁) = PowerSeries.coeff n (φ S₂)

/-- Support of an overlap series in nonpositive powers of `x`, cutting out `k[x^{-1}][[t]]`. -/
def IsOneSided (S : Overlap k) : Prop :=
  ∀ n : ℕ, ∀ e : ℤ, 0 < e → (PowerSeries.coeff n S).coeff e = 0

/-- The formal power series `∑_{n ≥ 0} [x^{-j} t^n] S · t^n ∈ k[[t]]` attached to `j ≥ 0`. -/
noncomputable def negCoeffSeries (S : Overlap k) (j : ℕ) : PowerSeries k :=
  PowerSeries.mk fun n => (PowerSeries.coeff n S).coeff (-(j : ℤ))

/-- Preservation of the defining ideal `(t)` by a chart automorphism. -/
def PreservesIdealT (ψ : Chart k ≃ₐ[k] Chart k) : Prop :=
  PowerSeries.constantCoeff (ψ PowerSeries.X) = 0

/-- Intertwining modulo `t^N` of two overlap transitions `φ₁, φ₂` by chart automorphisms `ψ₀, ψ₁`
admitting compatible overlap extensions `Ψ₀, Ψ₁`. -/
def IntertwinesMod (φ₁ φ₂ : Overlap k ≃ₐ[k] Overlap k)
    (ψ₀ ψ₁ : Chart k ≃ₐ[k] Chart k) (N : ℕ) : Prop :=
  ∃ Ψ₀ Ψ₁ : Overlap k ≃ₐ[k] Overlap k,
    (∀ f : Chart k, Ψ₀ (toOverlap k f) = toOverlap k (ψ₀ f)) ∧
    (∀ f : Chart k, Ψ₁ (toOverlap k f) = toOverlap k (ψ₁ f)) ∧
    ∀ S : Overlap k, ∀ n < N,
      PowerSeries.coeff n (Ψ₁ (φ₁ S)) = PowerSeries.coeff n (φ₂ (Ψ₀ S))

/-- Exact intertwining of two overlap transitions `φ₁, φ₂` by chart automorphisms `ψ₀, ψ₁`
admitting compatible overlap extensions `Ψ₀, Ψ₁`. -/
def Intertwines (φ₁ φ₂ : Overlap k ≃ₐ[k] Overlap k)
    (ψ₀ ψ₁ : Chart k ≃ₐ[k] Chart k) : Prop :=
  ∃ Ψ₀ Ψ₁ : Overlap k ≃ₐ[k] Overlap k,
    (∀ f : Chart k, Ψ₀ (toOverlap k f) = toOverlap k (ψ₀ f)) ∧
    (∀ f : Chart k, Ψ₁ (toOverlap k f) = toOverlap k (ψ₁ f)) ∧
    ∀ S : Overlap k, Ψ₁ (φ₁ S) = φ₂ (Ψ₀ S)

end PublicDefinitions

/-! ## Section 1: Basic overlap calculus and `(t)`-adic substitution automorphisms -/

section MainTheorems

variable {k : Type*} [Field k]

/-- Existence and uniqueness of `(t)`-adically continuous substitution `k`-algebra automorphisms of
the formal overlap algebra `k[x, x^{-1}][[t]]` with `φ(x) = u` and `φ(t) = w`, whenever
`u ≡ x^{-1} (mod t)` and `w ≡ x^s t (mod t^2)` for some `s ∈ ℤ`. -/
theorem overlap_subst_aut (k : Type*) [Field k] (u w : Overlap k) (s : ℤ)
    (hu : PowerSeries.constantCoeff u = LaurentPolynomial.T (-1))
    (hw0 : PowerSeries.constantCoeff w = 0)
    (hw1 : PowerSeries.coeff 1 w = LaurentPolynomial.T s) :
    ∃ φ : Overlap k ≃ₐ[k] Overlap k,
      φ (coordinateX k) = u ∧
      φ PowerSeries.X = w ∧
      IsTAdicContinuous k φ.toAlgHom ∧
      ∀ ψ : Overlap k →ₐ[k] Overlap k,
        IsTAdicContinuous k ψ → ψ (coordinateX k) = u → ψ PowerSeries.X = w →
          ψ = φ.toAlgHom := by
  sorry

/-- **Weighted standard thickenings theorem (resolving Question 1 at `d = 1`).**
For every field `k` and every integer `d ≥ 1`, the standard transition `φ(x) = x^{-1}`,
`φ(t) = t x^{-d}` is an involutive `k`-algebra automorphism of `k[x, x^{-1}][[t]]` whose global
formal functions are precisely the constants `k` and whose formal-rational functions are
precisely the rational functions `k(x, t)`. -/
theorem standard_thickening_rational (k : Type*) [Field k] (d : ℕ) (hd : 1 ≤ d) :
    ∃ φ : Overlap k ≃ₐ[k] Overlap k,
      φ (coordinateX k) = inverseX k ∧
      φ PowerSeries.X = PowerSeries.X * PowerSeries.C (LaurentPolynomial.T (-(d : ℤ))) ∧
      (∀ S : Overlap k, φ (φ S) = S) ∧
      (∀ f : Chart k,
        IsGlobalRegular k φ f ↔ ∃ c : k, f = algebraMap k (Chart k) c) ∧
      (∀ f g : Chart k, g ≠ 0 → (Compatible k φ f g ↔ IsRational k f g)) := by
  sorry

/-- **Formal Weierstrass preparation in `k[x][[t]]`.**
Every nonzero chart series `g ∈ k[x][[t]]` can be multiplied by a unit `u ∈ (k[x][[t]])ˣ` to the
form `t^r P`, where `P ∈ k[x][[t]]` has monic constant term of degree `d` and every `t`-coefficient
of `P` has `x`-degree at most `d`. -/
theorem weierstrass_preparation_chart (k : Type*) [Field k] (g : Chart k) (hg : g ≠ 0) :
    ∃ (u P : Chart k) (r d : ℕ),
      IsUnit u ∧
      u * g = PowerSeries.X ^ r * P ∧
      P ≠ 0 ∧
      (PowerSeries.constantCoeff P).Monic ∧
      (PowerSeries.constantCoeff P).natDegree = d ∧
      ∀ n : ℕ, (PowerSeries.coeff n P).natDegree ≤ d := by
  sorry

/-- **Formal GAGA rationality and polynomial recurrence theorem.**
Let `φ` be a `k`-algebra automorphism of `k[x, x^{-1}][[t]]` carrying `k[x][[t]]` into the
nonpositive-`x` subring `k[x^{-1}][[t]]`. If `f, g ∈ k[x][[t]]` (`g ≠ 0`) are `φ`-compatible:
1. There exist `D ≥ 0` and `A₀, B₀ ∈ k[[t]][x]` of `x`-degree at most `D` with `B₀ ≠ 0` such
   that `f' B₀ = g' A₀` (for the partner fraction) and `φ(f) B₀ = φ(g) A₀`.
2. If moreover every negative-`x` coefficient series `negCoeffSeries (φ f) j` and
   `negCoeffSeries (φ g) j` comes from a polynomial `p_j, q_j ∈ k[t]`, then linear descent from
   `Frac(k[[t]])` to `Frac(k[t])` produces polynomials `a_i, b_i ∈ k[t]` (`0 ≤ i ≤ D`), not all
   `b_i` zero, satisfying `∑_{i ≤ D} b_i p_{J - i} = ∑_{i ≤ D} a_i q_{J - i}` for all `J ≥ D`. -/
theorem formal_gaga_polynomial_recurrence (k : Type*) [Field k]
    (φ : Overlap k ≃ₐ[k] Overlap k)
    (hφ : ∀ h : Chart k, IsOneSided k (φ (toOverlap k h)))
    (f g : Chart k) (hg : g ≠ 0) (hcompat : Compatible k φ f g) :
    (∃ (D : ℕ) (A₀ B₀ : Chart k),
      B₀ ≠ 0 ∧
      (∀ n : ℕ, (PowerSeries.coeff n A₀).natDegree ≤ D) ∧
      (∀ n : ℕ, (PowerSeries.coeff n B₀).natDegree ≤ D) ∧
      φ (toOverlap k f) * toOverlap k B₀ = φ (toOverlap k g) * toOverlap k A₀) ∧
    (∀ p q : ℕ → Polynomial k,
      (∀ j : ℕ, negCoeffSeries k (φ (toOverlap k f)) j = (p j : PowerSeries k)) →
      (∀ j : ℕ, negCoeffSeries k (φ (toOverlap k g)) j = (q j : PowerSeries k)) →
      ∃ (D : ℕ) (a b : ℕ → Polynomial k),
        (∃ i ≤ D, b i ≠ 0) ∧
        ∀ J : ℕ, D ≤ J →
          ∑ i ∈ Finset.range (D + 1), b i * p (J - i) =
            ∑ i ∈ Finset.range (D + 1), a i * q (J - i)) := by
  sorry

/-- **Sharp dichotomy for nonpositive normal-bundle degrees (`d = 0` and `d = -m < 0`).**
1. For `d = 0` (`φ(x) = x^{-1}`, `φ(t) = t`, the trivial formal thickening `P^1_k × Spf k[[t]]`),
   the formal-rational functions are precisely the fractions of bounded `x`-degree in
   `Frac(k[[t]][x])`, which strictly contains `k(x, t)`.
2. For every `m ≥ 1` (`d = -m < 0`, `φ(x) = x^{-1}`, `φ(t) = t x^m`, normal bundle `O(-m)`), the
   global formal functions are precisely `{∑ f_n(x) t^n : ∀ n, deg f_n ≤ m n}`, containing
   elements outside `k(x, t)`. -/
theorem nonpositive_degree_dichotomy (k : Type*) [Field k] :
    (∃ φ : Overlap k ≃ₐ[k] Overlap k,
      φ (coordinateX k) = inverseX k ∧
      φ PowerSeries.X = PowerSeries.X ∧
      (∀ f g : Chart k, g ≠ 0 → (Compatible k φ f g ↔ IsXDegreeRational k f g)) ∧
      (∃ f : Chart k, IsGlobalRegular k φ f ∧ ¬ IsRational k f 1)) ∧
    (∀ m : ℕ, 1 ≤ m →
      ∃ φ : Overlap k ≃ₐ[k] Overlap k,
        φ (coordinateX k) = inverseX k ∧
        φ PowerSeries.X = PowerSeries.X * PowerSeries.C (LaurentPolynomial.T (m : ℤ)) ∧
        (∀ f : Chart k,
          IsGlobalRegular k φ f ↔ ∀ n : ℕ, (PowerSeries.coeff n f).natDegree ≤ m * n) ∧
        (∃ f : Chart k, IsGlobalRegular k φ f ∧ ¬ IsRational k f 1)) := by
  sorry

/-- **Multi-parameter wild formal thickenings theorem (resolving Questions 2 and 3).**
For every field `k` of arbitrary characteristic, every integer threshold `m ≥ 1`, and all integer
exponents `2 ≤ a < b`, there exists a `k`-algebra automorphism `φ` of `k[x, x^{-1}][[t]]` sending
`x` to `x^{-1} + ∑_{j ≥ m} t^{j^a} x^{-j}` and `t` to `t x^{-1} + ∑_{j ≥ max m 2} t^{j^b} x^{-j}`;
it glues the reduced projective line with normal bundle `O(1)`, and its field of formal-rational
functions consists solely of the constants `k`. -/
theorem wild_family_constant (k : Type*) [Field k] (m a b : ℕ)
    (hm : 1 ≤ m) (ha : 2 ≤ a) (hab : a < b) :
    ∃ φ : Overlap k ≃ₐ[k] Overlap k,
      φ (coordinateX k) = wildX k m a ∧
      φ PowerSeries.X = wildT k m b ∧
      GluesLine k φ ∧
      ∀ f g : Chart k, g ≠ 0 → (Compatible k φ f g ↔ IsConstant k f g) := by
  sorry

/-- **Countably infinitely many pairwise chart-inequivalent wild thickenings (strengthening Q3).**
For every field `k`, the sequence of wild transitions `Φ r` (`r ≥ 0`) attached to `(r + 3, 2, 3)`
glues the projective line with normal bundle `O(1)`, has formal-rational function field `k`,
agrees with the standard `P^2` transition `φ₁` modulo `t^{(r + 3)^2}`, admits no `(t)`-preserving
chart intertwining with `φ₁` modulo `t^{(r + 3)^2 + 1}` (even allowing chart reversal), and is
pairwise chart-inequivalent (both directly and up to chart reversal) for all `r ≠ s`. -/
theorem wild_family_infinitely_many_nonisomorphic (k : Type*) [Field k] :
    ∃ (φ₁ : Overlap k ≃ₐ[k] Overlap k) (Φ : ℕ → Overlap k ≃ₐ[k] Overlap k),
      φ₁ (coordinateX k) = inverseX k ∧
      φ₁ PowerSeries.X = PowerSeries.X * inverseX k ∧
      (∀ r : ℕ,
        Φ r (coordinateX k) = wildX k (r + 3) 2 ∧
        Φ r PowerSeries.X = wildT k (r + 3) 3 ∧
        GluesLine k (Φ r) ∧
        (∀ f g : Chart k, g ≠ 0 → (Compatible k (Φ r) f g ↔ IsConstant k f g)) ∧
        IntertwinesMod k (Φ r) φ₁ (AlgEquiv.refl) (AlgEquiv.refl) ((r + 3) ^ 2) ∧
        (∀ ψ₀ ψ₁ : Chart k ≃ₐ[k] Chart k,
          PreservesIdealT k ψ₀ → PreservesIdealT k ψ₁ →
            ¬ IntertwinesMod k (Φ r) φ₁ ψ₀ ψ₁ ((r + 3) ^ 2 + 1) ∧
            ¬ IntertwinesMod k (Φ r).symm φ₁ ψ₀ ψ₁ ((r + 3) ^ 2 + 1))) ∧
      (∀ r s : ℕ, r ≠ s → ∀ ψ₀ ψ₁ : Chart k ≃ₐ[k] Chart k,
        PreservesIdealT k ψ₀ → PreservesIdealT k ψ₁ →
          ¬ Intertwines k (Φ r) (Φ s) ψ₀ ψ₁ ∧
          ¬ Intertwines k (Φ r).symm (Φ s) ψ₀ ψ₁) := by
  sorry

end MainTheorems

/-- **Complete affirmative resolution of all three questions over every field `k`.**
1. The standard transition `φ₁(x) = x^{-1}`, `φ₁(t) = t x^{-1}` has formal-rational function field
   `k(x, t)`.
2. The explicit lacunary transition `φ₂(x) = x^{-1} + ∑_{j ≥ 1} t^{j^2} x^{-j}`,
   `φ₂(t) = ∑_{j ≥ 1} t^{j^3} x^{-j}` has formal-rational function field `k`.
3. There exists an explicit `k`-algebra automorphism `φ₃` of `k[x, x^{-1}][[t]]` gluing the reduced
   projective line with normal bundle `O(1)` whose formal-rational function field is `k`. -/
theorem mathoverflow_511466 (k : Type*) [Field k] :
    (∃ φ : Overlap k ≃ₐ[k] Overlap k,
      φ (coordinateX k) = inverseX k ∧
      φ PowerSeries.X = PowerSeries.X * inverseX k ∧
      ∀ (f g : Chart k), g ≠ 0 → (Compatible k φ f g ↔ IsRational k f g)) ∧
    (∃ φ : Overlap k ≃ₐ[k] Overlap k,
      φ (coordinateX k) = inverseX k + sparseSeries k 2 ∧
      φ PowerSeries.X = sparseSeries k 3 ∧
      ∀ (f g : Chart k), g ≠ 0 → (Compatible k φ f g ↔ IsConstant k f g)) ∧
    (∃ φ : Overlap k ≃ₐ[k] Overlap k, GluesLine k φ ∧
      ∀ (f g : Chart k), g ≠ 0 → (Compatible k φ f g ↔ IsConstant k f g)) := by
  sorry

end Mathoverflow511466

end
