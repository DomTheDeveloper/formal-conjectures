module

public import DensityHypothesis.Weighted
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Completed.Basic
import TauCeti.NumberTheory.LSeries.CompletedRiemannZeta
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The endpoint estimate from the order-one growth of the entire completion of ζ. -/

open Filter Topology TauCeti.LFunctions

namespace DensityHypothesis

/-- The polynomial factor and the completion factor preserve multiplicity in the open strip.
The polynomial calculation follows the Tau Ceti proof for the positive half-plane. -/
private theorem completion_order_eq {s : ℂ} (hpos : 0 < s.re) (hlt : s.re < 1) :
    analyticOrderAt zetaEntireCompletion s = analyticOrderAt riemannZeta s := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hpos
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hlt
  have hc : AnalyticAt ℂ (fun z : ℂ ↦ z * (z - 1)) s :=
    analyticAt_id.mul (analyticAt_id.sub analyticAt_const)
  have hc0 : s * (s - 1) ≠ 0 := mul_ne_zero hs0 (sub_ne_zero.mpr hs1)
  have he : zetaEntireCompletion =ᶠ[𝓝 s] (fun z : ℂ ↦ z * (z - 1)) * completedRiemannZeta := by
    filter_upwards [eventually_ne_nhds hs0, eventually_ne_nhds hs1] with z hz0 hz1
    exact zetaEntireCompletion_eq_mul hz0 hz1
  rw [analyticOrderAt_congr he, analyticOrderAt_mul hc (TauCeti.analyticAt_completedRiemannZeta hs0 hs1),
    hc.analyticOrderAt_eq_zero.mpr hc0, zero_add,
    ← DirichletCharacter.completedLFunction_modOne_eq (χ := (1 : DirichletCharacter ℂ 1)),
    (1 : DirichletCharacter ℂ 1).analyticOrderAt_completedLFunction hpos (.inl hs1),
    DirichletCharacter.LFunction_modOne_eq]

/-- For every positive ε the count on the critical line and to its right is O(T^(1+ε)). -/
public theorem critical_line_estimate (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (zetaZeroCount (1 / 2) T : ℝ) ≤ C * T ^ (1 + ε) := by
  let m (z : ℂ) : ℝ := analyticOrderNatAt zetaEntireCompletion z
  apply endpoint_of_weighted_sum ε hε m (fun z ↦ Nat.cast_nonneg _)
  · intro z hpos hlt
    simp only [m, analyticOrderNatAt, completion_order_eq hpos hlt]
  · have hp : (1 : ℝ) < 1 + ε := by linarith
    have hs := orderLE_zetaEntireCompletion.summable_analyticOrderNatAt_mul_norm_inv_rpow
      differentiable_zetaEntireCompletion hp
    have hinj : Function.Injective (Subtype.val : {z : ℂ // z ≠ 0} → ℂ) := Subtype.val_injective
    refine (hinj.summable_iff (f := fun z : ℂ ↦ m z * ‖z‖ ^ (-(1 + ε))) ?_).mp ?_
    · intro z hz
      have hz0 : z = 0 := by
        by_contra hne
        exact hz ⟨⟨z, hne⟩, rfl⟩
      subst z
      have horder : analyticOrderNatAt zetaEntireCompletion 0 = 0 :=
        Complex.analyticOrderNatAt_eq_zero_of_ne_zero (by simp)
      simp [m, horder]
    · exact hs.congr fun z ↦ by
        simp only [m, Function.comp_apply, Real.inv_rpow (norm_nonneg _),
          Real.rpow_neg (norm_nonneg _)]

end DensityHypothesis
