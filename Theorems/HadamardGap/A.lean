import Mathlib

/-!
# Hadamard gap theorem: statement A (Noether)

Source: Wikipedia, "Hadamard gap theorem", section "Statement of the theorem"
(quoted in TuriMath/hadamard-gap-theorem#1).
-/

namespace TuriMath.HadamardGap.A

open Metric

/-- The coefficient sequence of `∑ₖ aₖ z^{nₖ}`: the coefficient of `z^m` is `aₖ` if `m = nₖ`,
and `0` if `m` is not of the form `nₖ`. (For injective `n`, `Function.extend` is exactly this.) -/
noncomputable def gapCoeff (n : ℕ → ℕ) (a : ℕ → ℂ) : ℕ → ℂ :=
  Function.extend n a 0

/-- The power series `∑ₘ (gapCoeff n a m) z^m` as a Mathlib formal power series over `ℂ`. -/
noncomputable def gapSeries (n : ℕ → ℕ) (a : ℕ → ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (gapCoeff n a)

/-- **Hadamard gap theorem.**

Mapping from the source quote to the Lean:
* "Let `0 < n₀ < n₁ < …` be a sequence of integers" — `n : ℕ → ℕ` with `0 < n 0` and
  `StrictMono n` (ℕ not ℤ: the terms are positive integers, and they are exponents).
* "such that `n_{k+1}/n_k ≥ λ > 1` for `k ≥ 0`" — `∃ λ : ℝ, 1 < λ ∧ ∀ k, λ * n k ≤ n (k+1)`
  (the first form, as the issue's notes ask; multiplied out, valid since `n k > 0`).
* "Let `(a_k)_{k≥0}` be a sequence of complex numbers" — `a : ℕ → ℂ`.
* "the power series `f(z) = ∑ a_k z^{n_k}`" — `gapSeries n a`, whose coefficient of `z^m` is
  `a k` when `m = n k` and `0` otherwise; as a function, `f z = ∑' k, a k * z ^ n k`.
* "has radius of convergence `1`" — `(gapSeries n a).radius = 1` (Mathlib's radius, in `ℝ≥0∞`).
* "Then the unit circle is a natural boundary for the series `f`" — there is no point `ζ` with
  `‖ζ‖ = 1`, open `U ∋ ζ` and `g : ℂ → ℂ` holomorphic on `U` (`DifferentiableOn ℂ g U`) with
  `g z = f z` for every `z ∈ U` with `‖z‖ < 1` (i.e. `z ∈ U ∩ ball 0 1`).
-/
def Statement : Prop :=
  ∀ (n : ℕ → ℕ) (a : ℕ → ℂ),
    0 < n 0 →
    StrictMono n →
    (∃ l : ℝ, 1 < l ∧ ∀ k, l * (n k : ℝ) ≤ (n (k + 1) : ℝ)) →
    (gapSeries n a).radius = 1 →
    ¬ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ U : Set ℂ, IsOpen U ∧ ζ ∈ U ∧ ∃ g : ℂ → ℂ,
        DifferentiableOn ℂ g U ∧ ∀ z ∈ U ∩ ball (0 : ℂ) 1, g z = ∑' k, a k * z ^ n k

/-! ## Sanity section

The hypotheses can all hold at once: `n k = 2^(k+1)`, `a k = 1`, `λ = 2`
(the series `∑ z^{2^{k+1}}`, radius of convergence `1`). -/

section Sanity

/-- The example exponents `n k = 2^(k+1)`. -/
def nEx (k : ℕ) : ℕ := 2 ^ (k + 1)

lemma nEx_strictMono : StrictMono nEx := fun i j hij =>
  Nat.pow_lt_pow_right (by norm_num) (by omega)

lemma coeff_norm_le (m : ℕ) : ‖gapCoeff nEx (fun _ => (1 : ℂ)) m‖ ≤ 1 := by
  unfold gapCoeff
  by_cases h : ∃ k, nEx k = m
  · obtain ⟨k, rfl⟩ := h
    rw [nEx_strictMono.injective.extend_apply]; simp
  · rw [Function.extend_apply' _ _ _ h]; simp

lemma coeff_nEx (k : ℕ) : gapCoeff nEx (fun _ => (1 : ℂ)) (nEx k) = 1 := by
  unfold gapCoeff
  rw [nEx_strictMono.injective.extend_apply]

lemma series_radius_eq_one : (gapSeries nEx (fun _ => (1 : ℂ))).radius = 1 := by
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    have hs := (gapSeries nEx (fun _ => (1 : ℂ))).summable_norm_mul_pow (r := 1) (by simpa using hlt)
    have ht := hs.tendsto_atTop_zero.comp nEx_strictMono.tendsto_atTop
    have h1 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 0) := by
      refine ht.congr fun k => ?_
      simp [gapSeries, coeff_nEx]
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)
  · have := (gapSeries nEx (fun _ => (1 : ℂ))).le_radius_of_bound 1 (r := 1) (fun m => by
      simpa [gapSeries, FormalMultilinearSeries.ofScalars_norm] using coeff_norm_le m)
    simpa using this

/-- All hypotheses of `Statement` hold simultaneously for `n k = 2^(k+1)`, `a k = 1`. -/
example :
    0 < nEx 0 ∧ StrictMono nEx ∧
    (∃ l : ℝ, 1 < l ∧ ∀ k, l * (nEx k : ℝ) ≤ (nEx (k + 1) : ℝ)) ∧
    (gapSeries nEx (fun _ => (1 : ℂ))).radius = 1 := by
  refine ⟨by simp [nEx], nEx_strictMono, ⟨2, by norm_num, fun k => ?_⟩, series_radius_eq_one⟩
  simp only [nEx, pow_succ]; push_cast; nlinarith [pow_pos (two_pos (α := ℝ)) k]

end Sanity

end TuriMath.HadamardGap.A
