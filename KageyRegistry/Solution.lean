/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Kagey13.Defs
import Kagey13.Recursion

public section

namespace KageyProblems13

/--
For every squarefree `j ≥ 2`, the positive indices where `j` is the least successful radicand
have the predicted natural density. The bound `j ≥ 2` is necessary: the value `1` never occurs, but
the product formula gives `1` for `j = 1`.
-/
theorem density_formula (j : ℕ) (hj : 2 ≤ j) (hsq : Squarefree j) :
    {n : ℕ | 0 < n ∧ IsValue n j}.HasDensity (predictedDensity j) :=
  density_formula_solution j hj hsq

/--
Peter Kagey's conjectured recursion for the densities. Every value `j` has a natural density `d j`.
If `j` is squarefree and at least two, then `d j` is `1 / √j` times the total density
`1 - ∑ i < j, d i` that is not taken by smaller values. All other values have density zero.
-/
theorem density_recursion :
    ∃ d : ℕ → ℝ, (∀ j, {n : ℕ | 0 < n ∧ IsValue n j}.HasDensity (d j)) ∧
      ∀ j, d j = if 2 ≤ j ∧ Squarefree j then
        (1 / Real.sqrt (j : ℝ)) * (1 - ∑ i ∈ Finset.range j, d i) else 0 :=
  density_recursion_solution

end KageyProblems13
