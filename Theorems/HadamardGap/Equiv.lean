import Mathlib
import Theorems.HadamardGap.A
import Theorems.HadamardGap.B

/-!
# Hadamard gap theorem: A ↔ B (Euler)

The bridge between A's `FormalMultilinearSeries.radius = 1` and B's convergence/divergence
conditions, plus the matching of the two "no continuation" conclusions (open set vs. disc).
Neither statement is proved here; each direction uses the other as hypothesis.
-/

namespace TuriMath.HadamardGap

open Metric

private lemma coeff_ne (n : ℕ → ℕ) (a : ℕ → ℂ) (hn : Function.Injective n) (k : ℕ) :
    A.gapCoeff n a (n k) = a k := by
  unfold A.gapCoeff; rw [hn.extend_apply]

/-- If `a k * z^(n k)` is summable then `‖z‖ ≤ radius`. -/
private lemma norm_le_radius (n : ℕ → ℕ) (a : ℕ → ℂ) (hn : Function.Injective n) (z : ℂ)
    (hs : Summable (fun k => a k * z ^ n k)) : (‖z‖₊ : ENNReal) ≤ (A.gapSeries n a).radius := by
  obtain ⟨C, hC⟩ := (hs.tendsto_atTop_zero.norm).bddAbove_range
  refine (A.gapSeries n a).le_radius_of_bound (max C 0) (fun m => ?_)
  simp only [A.gapSeries, FormalMultilinearSeries.ofScalars_norm]
  by_cases h : ∃ k, n k = m
  · obtain ⟨k, rfl⟩ := h
    rw [coeff_ne n a hn]
    have := hC ⟨k, rfl⟩
    simp only [norm_mul, norm_pow] at this
    simpa using this.trans (le_max_left _ _)
  · unfold A.gapCoeff
    rw [Function.extend_apply' _ _ _ h]
    simp only [Pi.zero_apply, norm_zero, zero_mul]
    exact le_max_right _ _

/-- If `‖z‖ < radius` then `a k * z^(n k)` is (absolutely) summable. -/
private lemma summable_of_lt (n : ℕ → ℕ) (a : ℕ → ℂ) (hn : Function.Injective n) (z : ℂ)
    (hz : (‖z‖₊ : ENNReal) < (A.gapSeries n a).radius) :
    Summable (fun k => a k * z ^ n k) := by
  have hs := (A.gapSeries n a).summable_norm_mul_pow hz
  have := hs.comp_injective hn
  refine Summable.of_norm ?_
  refine this.congr (fun k => ?_)
  simp [A.gapSeries, coeff_ne n a hn]

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA n a h0 hmono hgap hconv hdiv ζ hζ r hr g hg
    have hinj : Function.Injective n := strictMono_nat_of_lt_succ hmono |>.injective
    have hrad : (A.gapSeries n a).radius = 1 := by
      apply le_antisymm
      · by_contra hlt
        push Not at hlt
        obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
        have hr1 : (1 : ℝ) < r := by exact_mod_cast (by simpa using h1 : (1 : ENNReal) < r)
        have := summable_of_lt n a hinj (r : ℂ) (by simpa using h2)
        exact hdiv (r : ℂ) (by simpa using hr1) this
      · refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
        have hr1 : (r : ℝ) < 1 := by exact_mod_cast (by simpa using hr : (r : ENNReal) < 1)
        have := norm_le_radius n a hinj (r : ℂ) ?_
        · simpa using this
        · exact hconv (r : ℂ) (by simpa using hr1)
    by_contra hcon
    push Not at hcon
    refine hA n a h0 (strictMono_nat_of_lt_succ hmono) hgap hrad
      ⟨ζ, hζ, ball ζ r, isOpen_ball, mem_ball_self hr, g, hg, ?_⟩
    intro z ⟨hz, hz1⟩
    have := hcon z hz (by simpa using hz1)
    simpa [B.lacunarySum] using this
  · intro hB n a h0 hmono hgap hrad ⟨ζ, hζ, U, hU, hζU, g, hg, hfg⟩
    have hinj : Function.Injective n := hmono.injective
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU ζ hζU
    obtain ⟨z, hz, hz1, hne⟩ := hB n a h0 (fun k => hmono (Nat.lt_succ_self k)) hgap
      (fun z hz => summable_of_lt n a hinj z (by
        rw [hrad]; exact_mod_cast (show ‖z‖₊ < 1 from by exact_mod_cast hz)))
      (fun z hz hs => by
        have := norm_le_radius n a hinj z hs
        rw [hrad] at this
        have : ‖z‖ ≤ 1 := by exact_mod_cast (by exact_mod_cast this : ‖z‖₊ ≤ 1)
        exact absurd hz (not_lt.mpr this))
      ζ hζ r hr g (hg.mono hsub)
    exact hne (by simpa [B.lacunarySum] using hfg z ⟨hsub hz, by simpa using hz1⟩)

end TuriMath.HadamardGap
