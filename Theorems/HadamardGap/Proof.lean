import Mathlib
import Theorems.HadamardGap.A

/-!
# Hadamard gap theorem: proof (Euler)

Mordell's proof. If `f = ∑ aₖ z^{nₖ}` continued across `ζ`, then for the substitution
`ψ(w) = ζ · w^q (1+w)/2` (with `(q+1)/q < λ`) the function `F = f ∘ ψ` is holomorphic on a disc
`ball 0 (1+δ)`.  Its Taylor series in `w` is the "blocked" series with the `k`-th block living on
exponents `q nₖ … (q+1) nₖ`, blocks disjoint.  Summing absolute values at a real `r > 1` gives
`∑ |aₖ| (r^q (1+r)/2)^{nₖ} < ∞` with `r^q (1+r)/2 > 1`, contradicting radius `1`.
-/

namespace TuriMath.HadamardGap.Proof

open Metric

/-! ### Blocked series -/

section Blocks

/-- Exponent of the `j`-th term of the `k`-th block. -/
def blkIdx (q : ℕ) (n : ℕ → ℕ) (x : Σ k, Fin (n k + 1)) : ℕ := q * n x.1 + x.2

/-- Coefficient of the `j`-th term of the `k`-th block: `cₖ 2^{-nₖ} C(nₖ, j)`. -/
noncomputable def blkTerm (q : ℕ) (n : ℕ → ℕ) (c : ℕ → ℂ) (x : Σ k, Fin (n k + 1)) : ℂ :=
  c x.1 * (2 : ℂ)⁻¹ ^ n x.1 * ((n x.1).choose x.2 : ℂ)

/-- The coefficient sequence of the blocked series. -/
noncomputable def blkCoeff (q : ℕ) (n : ℕ → ℕ) (c : ℕ → ℂ) : ℕ → ℂ :=
  Function.extend (blkIdx q n) (blkTerm q n c) 0

lemma blkIdx_injective {q : ℕ} {n : ℕ → ℕ} (hmono : StrictMono n)
    (hblock : ∀ k, (q + 1) * n k < q * n (k + 1)) : Function.Injective (blkIdx q n) := by
  have key : ∀ (k k' : ℕ) (j : Fin (n k + 1)) (j' : Fin (n k' + 1)), k < k' →
      blkIdx q n ⟨k, j⟩ < blkIdx q n ⟨k', j'⟩ := by
    intro k k' j j' hk
    have h1 := hblock k
    have h2 : n (k + 1) ≤ n k' := hmono.monotone hk
    have h3 : q * n (k + 1) ≤ q * n k' := Nat.mul_le_mul_left q h2
    have := j.2
    simp only [blkIdx]
    nlinarith
  rintro ⟨k, j⟩ ⟨k', j'⟩ h
  rcases lt_trichotomy k k' with hk | rfl | hk
  · exact absurd h (key k k' j j' hk).ne
  · have : (j : ℕ) = j' := by simpa [blkIdx] using h
    rw [Fin.ext this]
  · exact absurd h (key k' k j' j hk).ne'

lemma blkCoeff_idx {q : ℕ} {n : ℕ → ℕ} (c : ℕ → ℂ) (hi : Function.Injective (blkIdx q n))
    (x : Σ k, Fin (n k + 1)) : blkCoeff q n c (blkIdx q n x) = blkTerm q n c x := by
  unfold blkCoeff; rw [hi.extend_apply]

lemma blkCoeff_zero {q : ℕ} {n : ℕ → ℕ} (c : ℕ → ℂ) (m : ℕ) (hm : m ∉ Set.range (blkIdx q n)) :
    blkCoeff q n c m = 0 := by
  unfold blkCoeff; rw [Function.extend_apply' _ _ _ (by simpa using hm)]; rfl

lemma binom_block {K : Type*} [Field K] (q n : ℕ) (w : K) :
    ∑ j : Fin (n + 1), ((2 : K)⁻¹) ^ n * (n.choose j : K) * w ^ (q * n + j)
      = (w ^ q * (1 + w) * (2 : K)⁻¹) ^ n := by
  rw [Fin.sum_univ_eq_sum_range (fun j => ((2 : K)⁻¹) ^ n * (n.choose j : K) * w ^ (q * n + j))
    (n + 1)]
  have : (w ^ q * (1 + w) * (2 : K)⁻¹) ^ n
      = (w ^ q) ^ n * (2 : K)⁻¹ ^ n * (w + 1) ^ n := by
    rw [mul_pow, mul_pow, add_comm 1 w, mul_right_comm]
  rw [this, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add, ← pow_mul]; simp; ring

lemma fiber_sum (q : ℕ) (n : ℕ → ℕ) (c : ℕ → ℂ) (w : ℂ) (k : ℕ) :
    ∑ j : Fin (n k + 1), blkTerm q n c ⟨k, j⟩ * w ^ blkIdx q n ⟨k, j⟩
      = c k * (w ^ q * (1 + w) * 2⁻¹) ^ n k := by
  rw [← binom_block (K := ℂ) q (n k) w, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [blkTerm, blkIdx]; ring

lemma fiber_norm_sum (q : ℕ) (n : ℕ → ℕ) (c : ℕ → ℂ) (r : ℝ) (k : ℕ) :
    ∑ j : Fin (n k + 1), ‖blkTerm q n c ⟨k, j⟩‖ * r ^ blkIdx q n ⟨k, j⟩
      = ‖c k‖ * (r ^ q * (1 + r) * 2⁻¹) ^ n k := by
  rw [← binom_block (K := ℝ) q (n k) r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [blkTerm, blkIdx, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this]; ring

lemma summable_blkTerm_iff {q : ℕ} {n : ℕ → ℕ} (c : ℕ → ℂ) (r : ℝ) (hr : 0 ≤ r) :
    Summable (fun x => ‖blkTerm q n c x‖ * r ^ blkIdx q n x)
      ↔ Summable (fun k => ‖c k‖ * (r ^ q * (1 + r) * 2⁻¹) ^ n k) := by
  rw [summable_sigma_of_nonneg (fun x => by positivity)]
  have : ∀ k, ∑' j : Fin (n k + 1), ‖blkTerm q n c ⟨k, j⟩‖ * r ^ blkIdx q n ⟨k, j⟩
      = ‖c k‖ * (r ^ q * (1 + r) * 2⁻¹) ^ n k := fun k => by
    rw [tsum_fintype, fiber_norm_sum q n c r k]
  simp only [this]
  exact ⟨fun h => h.2, fun h => ⟨fun k => Summable.of_finite, h⟩⟩

lemma summable_blk_iff {q : ℕ} {n : ℕ → ℕ} (c : ℕ → ℂ) (hi : Function.Injective (blkIdx q n))
    (r : ℝ) (hr : 0 ≤ r) :
    Summable (fun m => ‖blkCoeff q n c m‖ * r ^ m)
      ↔ Summable (fun k => ‖c k‖ * (r ^ q * (1 + r) * 2⁻¹) ^ n k) := by
  rw [← summable_blkTerm_iff c r hr, ← hi.summable_iff (f := fun m => ‖blkCoeff q n c m‖ * r ^ m)]
  · simp only [Function.comp_def, blkCoeff_idx c hi]
  · intro m hm; simp [blkCoeff_zero c m hm]

lemma hasSum_blk {q : ℕ} {n : ℕ → ℕ} (c : ℕ → ℂ) (hi : Function.Injective (blkIdx q n))
    (w : ℂ) (hs : Summable (fun k => ‖c k‖ * (‖w‖ ^ q * (1 + ‖w‖) * 2⁻¹) ^ n k)) :
    HasSum (fun m => blkCoeff q n c m * w ^ m) (∑' k, c k * (w ^ q * (1 + w) * 2⁻¹) ^ n k) := by
  have hg : Summable (fun k => c k * (w ^ q * (1 + w) * 2⁻¹) ^ n k) := by
    refine Summable.of_norm_bounded hs (fun k => ?_)
    rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (norm_nonneg _)
    rw [norm_mul, norm_mul, norm_pow]
    have h2 : ‖(2 : ℂ)⁻¹‖ = 2⁻¹ := by simp
    rw [h2]
    gcongr
    calc ‖1 + w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_add_le _ _
      _ = 1 + ‖w‖ := by simp
  have hf : Summable (fun x => blkTerm q n c x * w ^ blkIdx q n x) := by
    refine Summable.of_norm ?_
    simp only [norm_mul, norm_pow]
    exact (summable_blkTerm_iff c ‖w‖ (norm_nonneg w)).2 hs
  have h1 : HasSum (fun x => blkTerm q n c x * w ^ blkIdx q n x)
      (∑' k, c k * (w ^ q * (1 + w) * 2⁻¹) ^ n k) :=
    hg.hasSum.sigma_of_hasSum (fun k => by
      rw [← fiber_sum q n c w k]; exact hasSum_fintype _) hf
  rw [← hi.hasSum_iff (f := fun m => blkCoeff q n c m * w ^ m)]
  · simpa only [Function.comp_def, blkCoeff_idx c hi] using h1
  · intro m hm; simp [blkCoeff_zero c m hm]

lemma le_radius_blk {q : ℕ} {n : ℕ → ℕ} (c : ℕ → ℂ) (hi : Function.Injective (blkIdx q n))
    (r : NNReal)
    (hs : Summable (fun k => ‖c k‖ * ((r : ℝ) ^ q * (1 + r) * 2⁻¹) ^ n k)) :
    (r : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ (blkCoeff q n c)).radius := by
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  simpa [FormalMultilinearSeries.ofScalars_norm] using (summable_blk_iff c hi r r.2).2 hs

end Blocks

/-! ### Radius of the gap series -/

section Radius

lemma gapCoeff_idx {n : ℕ → ℕ} (a : ℕ → ℂ) (hn : Function.Injective n) (k : ℕ) :
    A.gapCoeff n a (n k) = a k := by
  unfold A.gapCoeff; rw [hn.extend_apply]

lemma summable_of_lt_radius {n : ℕ → ℕ} (a : ℕ → ℂ) (hn : Function.Injective n) (r : NNReal)
    (hr : (r : ENNReal) < (A.gapSeries n a).radius) :
    Summable (fun k => ‖a k‖ * (r : ℝ) ^ n k) := by
  have := ((A.gapSeries n a).summable_norm_mul_pow hr).comp_injective hn
  refine this.congr (fun k => ?_)
  simp [A.gapSeries, FormalMultilinearSeries.ofScalars_norm, gapCoeff_idx a hn]

lemma le_radius_of_summable {n : ℕ → ℕ} (a : ℕ → ℂ) (hn : Function.Injective n) (r : NNReal)
    (hs : Summable (fun k => ‖a k‖ * (r : ℝ) ^ n k)) :
    (r : ENNReal) ≤ (A.gapSeries n a).radius := by
  obtain ⟨C, hC⟩ := hs.tendsto_atTop_zero.bddAbove_range
  refine (A.gapSeries n a).le_radius_of_bound (max C 0) (fun m => ?_)
  simp only [A.gapSeries, FormalMultilinearSeries.ofScalars_norm]
  by_cases h : ∃ k, n k = m
  · obtain ⟨k, rfl⟩ := h
    rw [gapCoeff_idx a hn]
    exact (hC ⟨k, rfl⟩).trans (le_max_left _ _)
  · unfold A.gapCoeff
    rw [Function.extend_apply' _ _ _ h]
    simp only [Pi.zero_apply, norm_zero, zero_mul]
    exact le_max_right _ _

end Radius

/-! ### Elementary facts -/

section Elementary

lemma norm_phi_lt {q : ℕ} (w : ℂ) (hw : ‖w‖ ≤ 1) (hw1 : w ≠ 1) :
    ‖w ^ q * (1 + w) * 2⁻¹‖ < 1 := by
  have h2 : ‖1 + w‖ < 2 := by
    by_contra hcon
    push Not at hcon
    have h4 : (4 : ℝ) ≤ ‖1 + w‖ ^ 2 := by nlinarith
    have e1 : ‖1 + w‖ ^ 2 = (1 + w.re) ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have e2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h5 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    have hx : 1 ≤ w.re := by nlinarith
    have hy : w.im = 0 := by nlinarith [sq_nonneg w.im, sq_nonneg w.re]
    have hx' : w.re = 1 := by nlinarith [sq_nonneg w.im]
    exact hw1 (Complex.ext (by simpa using hx') (by simpa using hy))
  have h3 : ‖w‖ ^ q ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
  have : ‖(2 : ℂ)⁻¹‖ = 2⁻¹ := by simp
  rw [norm_mul, norm_mul, norm_pow, this]
  have h6 : ‖w‖ ^ q * ‖1 + w‖ < 2 := by
    calc ‖w‖ ^ q * ‖1 + w‖ ≤ 1 * ‖1 + w‖ := by gcongr
      _ < 2 := by linarith
  linarith

lemma rho_lt_one {q : ℕ} (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) : r ^ q * (1 + r) * 2⁻¹ < 1 := by
  have : r ^ q ≤ 1 := pow_le_one₀ h0 h1.le
  have : 0 ≤ r ^ q := pow_nonneg h0 q
  nlinarith

lemma one_lt_rho {q : ℕ} (r : ℝ) (h1 : 1 < r) : 1 < r ^ q * (1 + r) * 2⁻¹ := by
  have : 1 ≤ r ^ q := one_le_pow₀ h1.le
  nlinarith

end Elementary

end TuriMath.HadamardGap.Proof

namespace TuriMath.HadamardGap

open Metric Proof

/-- **Hadamard gap theorem.** -/

theorem main : A.Statement := by
  intro n a h0 hmono ⟨l, hl, hgap⟩ hrad ⟨ζ, hζ, U, hU, hζU, g, hg, hfg⟩
  have hinj : Function.Injective n := hmono.injective
  -- the integer `q` with `(q+1)/q < λ`
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / (l - 1))
  have hl1 : 0 < l - 1 := by linarith
  have hql : (q : ℝ) + 1 < q * l := by
    have := (div_lt_iff₀ hl1).1 hq
    nlinarith
  have hblock : ∀ k, (q + 1) * n k < q * n (k + 1) := by
    intro k
    have hnk : (0 : ℝ) < n k := by
      have : 0 < n k := lt_of_lt_of_le h0 (hmono.monotone (Nat.zero_le k))
      exact_mod_cast this
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have : ((q : ℝ) + 1) * n k < q * n (k + 1) := by
      calc ((q : ℝ) + 1) * n k < q * l * n k := by gcongr
        _ = q * (l * n k) := by ring
        _ ≤ q * n (k + 1) := by gcongr; exact hgap k
    exact_mod_cast this
  set c : ℕ → ℂ := fun k => a k * ζ ^ n k with hc
  have hcn : ∀ k, ‖c k‖ = ‖a k‖ := fun k => by simp [hc, hζ]
  have hi : Function.Injective (blkIdx q n) := blkIdx_injective hmono hblock
  -- summability of `‖aₖ‖ rⁿᵏ` for `r < 1`, and non-summability for `r > 1`
  have hsum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun k => ‖a k‖ * r ^ n k) := by
    intro r h0 h1
    lift r to NNReal using h0
    refine summable_of_lt_radius a hinj r ?_
    rw [hrad]; exact_mod_cast h1
  have hnsum : ∀ r : ℝ, 1 < r → ¬ Summable (fun k => ‖a k‖ * r ^ n k) := by
    intro r h1 hs
    have h0 : 0 ≤ r := by linarith
    lift r to NNReal using h0
    have := le_radius_of_summable a hinj r hs
    rw [hrad] at this
    have : (r : ℝ) ≤ 1 := by exact_mod_cast this
    linarith
  have hsumc : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun k => ‖c k‖ * (r ^ q * (1 + r) * 2⁻¹) ^ n k) := by
    intro r h0 h1
    simp only [hcn]
    exact hsum _ (by positivity) (rho_lt_one r h0 h1)
  -- the substitution
  let φ : ℂ → ℂ := fun w => w ^ q * (1 + w) * 2⁻¹
  let ψ : ℂ → ℂ := fun w => ζ * φ w
  have hψd : Differentiable ℂ ψ := by fun_prop
  have hψc : Continuous ψ := hψd.continuous
  have hψ1 : ψ 1 = ζ := by simp [ψ, φ]; norm_num
  have hnψ : ∀ w, ‖ψ w‖ = ‖φ w‖ := fun w => by simp [ψ, hζ]
  let f : ℂ → ℂ := fun z => ∑' k, a k * z ^ n k
  -- `f` is differentiable on the unit disc
  have hfd : DifferentiableOn ℂ f (ball 0 1) := by
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa using hz
    set r : ℝ := (‖z‖ + 1) / 2 with hr
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := by rw [hr]; linarith
    have hzr : ‖z‖ < r := by rw [hr]; linarith
    have hd : DifferentiableOn ℂ f (ball 0 r) :=
      Complex.differentiableOn_tsum_of_summable_norm (hsum r hr0 hr1)
        (fun k => by fun_prop) isOpen_ball (fun k w hw => by
          have hw' : ‖w‖ < r := by simpa using hw
          rw [norm_mul, norm_pow]
          gcongr)
    exact (hd.differentiableAt (isOpen_ball.mem_nhds (by simpa using hzr))).differentiableWithinAt
  -- the function `F`
  let F : ℂ → ℂ := fun w => if ‖ψ w‖ < 1 then f (ψ w) else g (ψ w)
  let V : Set ℂ := {w | ‖ψ w‖ < 1}
  let O : Set ℂ := ψ ⁻¹' U
  have hV : IsOpen V := isOpen_lt (continuous_norm.comp hψc) continuous_const
  have hO : IsOpen O := hU.preimage hψc
  have hFV : ∀ w ∈ V, F w = f (ψ w) := fun w hw => by simp only [F]; exact if_pos (show ‖ψ w‖ < 1 from hw)
  have hFO : ∀ w ∈ O, F w = g (ψ w) := by
    intro w hw
    by_cases h : ‖ψ w‖ < 1
    · simp only [F]; rw [if_pos h]
      exact (hfg (ψ w) ⟨hw, by simpa using h⟩).symm
    · simp only [F]; rw [if_neg h]
  have hFd : DifferentiableOn ℂ F (V ∪ O) := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    rcases hw with hw | hw
    · have hw' : ‖ψ w‖ < 1 := hw
      have h1 : DifferentiableAt ℂ f (ψ w) :=
        (hfd (ψ w) (by simpa using hw')).differentiableAt
          (isOpen_ball.mem_nhds (by simpa using hw'))
      exact (h1.comp w (hψd w)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hV.mem_nhds hw) hFV)
    · have h1 : DifferentiableAt ℂ g (ψ w) :=
        (hg (ψ w) hw).differentiableAt (hU.mem_nhds hw)
      exact (h1.comp w (hψd w)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hO.mem_nhds hw) hFO)
  -- the closed unit disc is covered
  have hcover : closedBall (0 : ℂ) 1 ⊆ V ∪ O := by
    intro w hw
    by_cases h1 : w = 1
    · right; subst h1; show ψ 1 ∈ U; rw [hψ1]; exact hζU
    · left
      show ‖ψ w‖ < 1
      rw [hnψ]; exact norm_phi_lt w (by simpa using hw) h1
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (hV.union hO) hcover
  rw [thickening_closedBall hδ zero_le_one] at hsub
  -- Taylor expansion of `F` on a disc of radius `1 + δ/2`
  set R : NNReal := (1 + δ / 2).toNNReal with hR
  have hRc : (R : ℝ) = 1 + δ / 2 := Real.coe_toNNReal _ (by positivity)
  have hRpos : 0 < R := by
    rw [← NNReal.coe_pos, hRc]; positivity
  have hdR : DifferentiableOn ℂ F (closedBall 0 R) := by
    refine hFd.mono (fun w hw => hsub ?_)
    have : ‖w‖ ≤ 1 + δ / 2 := by simpa [hRc] using hw
    simp only [mem_ball, dist_zero_right]
    linarith
  have hFp := hdR.hasFPowerSeriesOnBall hRpos
  -- the blocked series also represents `F`
  let P : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (blkCoeff q n c)
  have hPrad : (1 : ENNReal) ≤ P.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    exact le_radius_blk c hi r (hsumc r r.2 hr1)
  have hFy : ∀ y : ℂ, ‖y‖ < 1 → F y = ∑' k, c k * (y ^ q * (1 + y) * 2⁻¹) ^ n k := by
    intro y hy
    have hy1 : y ≠ 1 := by rintro rfl; simp at hy
    have hV' : y ∈ V := by
      show ‖ψ y‖ < 1
      rw [hnψ]; exact norm_phi_lt y hy.le hy1
    rw [hFV y hV']
    refine tsum_congr fun k => ?_
    simp only [ψ, φ, hc, mul_pow]; ring
  have hb : HasFPowerSeriesOnBall F P 0 1 :=
    { r_le := hPrad
      r_pos := one_pos
      hasSum := fun {y} hy => by
        have hy' : ‖y‖ < 1 := by
          have h : ‖y‖ₑ < 1 := by simpa using hy
          rwa [← ofReal_norm, ENNReal.ofReal_lt_one] at h
        rw [zero_add, hFy y hy']
        have := hasSum_blk c hi y (hsumc ‖y‖ (norm_nonneg y) hy')
        simpa [P, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using this }
  have hPeq : P = cauchyPowerSeries F 0 R :=
    hb.hasFPowerSeriesAt.eq_formalMultilinearSeries hFp.hasFPowerSeriesAt
  have hRle : (R : ENNReal) ≤ P.radius := by rw [hPeq]; exact hFp.r_le
  -- contradiction at a real `r > 1`
  set r : NNReal := (1 + δ / 4).toNNReal with hr
  have hrc : (r : ℝ) = 1 + δ / 4 := Real.coe_toNNReal _ (by positivity)
  have hrR : (r : ENNReal) < P.radius := by
    refine lt_of_lt_of_le ?_ hRle
    exact_mod_cast (show r < R by rw [← NNReal.coe_lt_coe, hrc, hRc]; linarith)
  have hs1 := P.summable_norm_mul_pow hrR
  have hs2 : Summable (fun m => ‖blkCoeff q n c m‖ * (r : ℝ) ^ m) := by
    simpa [P, FormalMultilinearSeries.ofScalars_norm] using hs1
  have hs3 := (summable_blk_iff c hi r r.2).1 hs2
  simp only [hcn] at hs3
  exact hnsum _ (one_lt_rho (r : ℝ) (by rw [hrc]; linarith)) hs3

end TuriMath.HadamardGap
