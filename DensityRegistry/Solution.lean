module

public import DensityHypothesis.Count
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import DensityHypothesis.Endpoint
import Main

public section

namespace DensityHypothesis

/-- The uniform density estimate for the positive-height, multiplicity-weighted count. -/
theorem density_hypothesis_zeta_zeros (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → 2 ≤ T →
      (zetaZeroCount σ T : ℝ) ≤ C * T ^ (2 * (1 - σ) + ε) :=
  density_of_endpoint riemannHypothesis ε (critical_line_estimate ε hε)

end DensityHypothesis
