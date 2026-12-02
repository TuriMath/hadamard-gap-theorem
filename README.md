# Hadamard gap theorem

Let `0 < n₀ < n₁ < …` be integers with `n_{k+1}/n_k ≥ λ > 1`, and `(aₖ)` complex numbers such that `f(z) = ∑ aₖ z^{nₖ}` has radius of convergence `1`. Then the unit circle is a natural boundary of `f`: no point of the circle has a neighbourhood on which `f` extends holomorphically.

**Source:** Wikipedia, "Hadamard gap theorem" (Hadamard 1892; Titchmarsh, *Theory of Functions*, p. 223; Mordell's proof).
**Status:** verified, Tier 3.

## What is checked

`Theorems/HadamardGap/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

Mordell's proof. Substitute `z = ζ·w^q(1+w)/2` with `(q+1)/q < λ`. The blocks of the transformed series are disjoint. If `f` extended across a point `ζ` of the circle, then `F = f∘ψ` would be holomorphic on a disc of radius `1+δ` (compactness of the closed unit disc, thickening of a compact set inside an open set). Its Cauchy power series is identified with the blocked series by uniqueness of power series, and absolute convergence at a real `r > 1` contradicts radius of convergence `1`. The hardest parts are the sigma-type rearrangement (blocked coefficients via `Function.extend` over an injective index) and the compactness step.

Main Mathlib lemmas: `DifferentiableOn.hasFPowerSeriesOnBall`, `HasFPowerSeriesAt.eq_formalMultilinearSeries`, `FormalMultilinearSeries.le_radius_of_summable_norm`, `FormalMultilinearSeries.summable_norm_mul_pow`, `Complex.differentiableOn_tsum_of_summable_norm`, `IsCompact.exists_thickening_subset_open`, `summable_sigma_of_nonneg`, `HasSum.sigma_of_hasSum`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
