import Mathlib

/-!
# Hadamard gap theorem: statement B (Gauss, blind to A)

Source (Wikipedia, "Hadamard gap theorem", "Statement of the theorem"):

> Let 0 < n₀ < n₁ < … be a sequence of integers such that n_{k+1}/n_k ≥ λ > 1 for k ≥ 0, …
> Let (a_k) be a sequence of complex numbers such that the power series f(z) = ∑ a_k z^{n_k}
> has radius of convergence 1. Then the unit circle is a natural boundary for the series f.

Mapping, one line per part of the quote (elementary phrasing throughout, no
`FormalMultilinearSeries`):

* "0 < n₀"                                  ↦ `0 < n 0`
* "n₀ < n₁ < … integers"                    ↦ `n : ℕ → ℕ` with `∀ k, n k < n (k + 1)`
* "n_{k+1}/n_k ≥ λ > 1 for k ≥ 0"           ↦ `∃ lam : ℝ, 1 < lam ∧ ∀ k, lam * n k ≤ n (k + 1)`
                                              (multiplied out; `n k > 0`, so the same thing)
* "(a_k) complex numbers"                   ↦ `a : ℕ → ℂ`
* "f(z) = ∑ a_k z^{n_k}"                    ↦ `lacunarySum n a z = ∑' k, a k * z ^ n k`
* "radius of convergence 1"                 ↦ the series converges at every `z` with `‖z‖ < 1`
                                              and fails to converge at every `z` with `‖z‖ > 1`
                                              (`Summable` over `ℂ`; this pins the radius to exactly 1)
* "the unit circle is a natural boundary"   ↦ `NoContinuationAcrossCircle f`: for every `ζ` with
                                              `‖ζ‖ = 1`, every radius `r > 0` and every `g`
                                              complex-differentiable on the disc `ball ζ r`,
                                              `g` differs from `f` somewhere in `ball ζ r ∩ {‖z‖ < 1}`.
                                              (No boundary point is regular; any open `U ∋ ζ`
                                              contains such a disc, so discs lose nothing.)
-/

namespace TuriMath.HadamardGap.B

open Metric

/-- The gap series `∑ a k * z ^ (n k)`, read as a plain `tsum` over `k`. -/
noncomputable def lacunarySum (n : ℕ → ℕ) (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' k, a k * z ^ n k

/-- No point of the unit circle is regular for `f`: there is no disc around a point `ζ` of the
circle carrying a holomorphic `g` that agrees with `f` on the part of the disc inside `‖z‖ < 1`. -/
def NoContinuationAcrossCircle (f : ℂ → ℂ) : Prop :=
  ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ r : ℝ, 0 < r → ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball ζ r) →
    ∃ z ∈ ball ζ r, ‖z‖ < 1 ∧ g z ≠ f z

/-- **Hadamard gap theorem**, statement B. -/
def Statement : Prop :=
  ∀ (n : ℕ → ℕ) (a : ℕ → ℂ),
    0 < n 0 →
    (∀ k, n k < n (k + 1)) →
    (∃ lam : ℝ, 1 < lam ∧ ∀ k, lam * (n k : ℝ) ≤ (n (k + 1) : ℝ)) →
    (∀ z : ℂ, ‖z‖ < 1 → Summable (fun k => a k * z ^ n k)) →
    (∀ z : ℂ, 1 < ‖z‖ → ¬ Summable (fun k => a k * z ^ n k)) →
    NoContinuationAcrossCircle (lacunarySum n a)

/-! ## Sanity section

The hypotheses can all hold at once: `n k = 2 ^ (k + 1)` (so `2, 4, 8, …`), `lam = 2`, `a k = 1`,
i.e. `f(z) = z² + z⁴ + z⁸ + …`. -/

section Sanity

/-- Concrete gaps: `n = 2, 4, 8, 16`, each at least twice the one before. -/
example : (2 : ℕ) ^ (0 + 1) = 2 ∧ (2 : ℕ) ^ (1 + 1) = 4 ∧ (2 : ℕ) ^ (2 + 1) = 8 := by decide
example : ∀ k < 3, 2 * 2 ^ (k + 1) ≤ 2 ^ (k + 1 + 1) := by decide

lemma sanity_pos : 0 < 2 ^ (0 + 1) := by norm_num

lemma sanity_mono : ∀ k : ℕ, 2 ^ (k + 1) < 2 ^ (k + 1 + 1) := fun k =>
  Nat.pow_lt_pow_right (by norm_num) (by omega)

lemma sanity_gap : ∃ lam : ℝ, 1 < lam ∧ ∀ k : ℕ, lam * ((2 ^ (k + 1) : ℕ) : ℝ) ≤ ((2 ^ (k + 1 + 1) : ℕ) : ℝ) :=
  ⟨2, by norm_num, fun k => by push_cast; ring_nf; rfl⟩

lemma sanity_conv : ∀ z : ℂ, ‖z‖ < 1 → Summable (fun k : ℕ => (1 : ℂ) * z ^ (2 ^ (k + 1))) := by
  intro z hz
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz) ?_
  intro k
  rw [one_mul, norm_pow]
  have hle : k ≤ 2 ^ (k + 1) := by
    have := Nat.lt_two_pow_self (n := k + 1)
    omega
  exact pow_le_pow_of_le_one (norm_nonneg z) hz.le hle

lemma sanity_div : ∀ z : ℂ, 1 < ‖z‖ → ¬ Summable (fun k : ℕ => (1 : ℂ) * z ^ (2 ^ (k + 1))) := by
  intro z hz hs
  have ht := hs.tendsto_atTop_zero
  have h1 : ∀ k : ℕ, 1 ≤ ‖(1 : ℂ) * z ^ (2 ^ (k + 1))‖ := fun k => by
    rw [one_mul, norm_pow]
    exact one_le_pow₀ hz.le
  have := (ht.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp))).exists
  obtain ⟨k, hk⟩ := this
  exact absurd (h1 k) (not_le.mpr hk)

/-- All five hypotheses of `Statement` hold together for `n k = 2 ^ (k + 1)`, `a k = 1`. -/
example :
    0 < (fun k : ℕ => 2 ^ (k + 1)) 0 ∧
    (∀ k, (fun k : ℕ => 2 ^ (k + 1)) k < (fun k : ℕ => 2 ^ (k + 1)) (k + 1)) ∧
    (∃ lam : ℝ, 1 < lam ∧ ∀ k, lam * (((fun k : ℕ => 2 ^ (k + 1)) k : ℕ) : ℝ) ≤
      (((fun k : ℕ => 2 ^ (k + 1)) (k + 1) : ℕ) : ℝ)) ∧
    (∀ z : ℂ, ‖z‖ < 1 → Summable (fun k => (fun _ : ℕ => (1 : ℂ)) k * z ^ (fun k : ℕ => 2 ^ (k + 1)) k)) ∧
    (∀ z : ℂ, 1 < ‖z‖ → ¬ Summable (fun k => (fun _ : ℕ => (1 : ℂ)) k * z ^ (fun k : ℕ => 2 ^ (k + 1)) k)) :=
  ⟨sanity_pos, sanity_mono, sanity_gap, sanity_conv, sanity_div⟩

/-- The conclusion is not empty: without gaps it can fail. For `n k = k`, `a k = 1`,
`f(z) = 1 + z + z² + … = 1/(1 - z)` continues across `ζ = -1` (take `r = 1`, `g z = (1 - z)⁻¹`). -/
example : ¬ NoContinuationAcrossCircle (lacunarySum (fun k => k) (fun _ => 1)) := by
  intro h
  have hg : DifferentiableOn ℂ (fun z : ℂ => (1 - z)⁻¹) (ball (-1) 1) := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.inv (by fun_prop)
    intro h0
    have hz1 : z = 1 := by linear_combination -h0
    subst hz1
    rw [mem_ball, dist_eq_norm] at hz
    norm_num at hz
  obtain ⟨z, -, hz, hne⟩ := h (-1) (by simp) 1 one_pos _ hg
  apply hne
  simp only [lacunarySum, one_mul]
  rw [tsum_geometric_of_norm_lt_one hz]

end Sanity

end TuriMath.HadamardGap.B
