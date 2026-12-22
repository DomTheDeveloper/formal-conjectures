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

public import Mathlib

/-!
# Kagey Problem 13: a density formula for OEIS A261865

For a positive integer `n`, OEIS A261865 is the least positive integer `k` for which a positive
integer multiple of `√k` lies strictly between `n` and `n + 1`. For every squarefree `j ≥ 2`, the
set of positive indices where the sequence has value `j` has natural density
`(1 / √j) * ∏ (1 - 1 / √s)`, where `s` runs over the squarefree integers with `2 ≤ s < j`.
Every other value has density zero. This is Peter Kagey's conjecture, in its product form
(`density_formula`) and in its recursive form (`density_recursion`).

*References:*
- [Peter Kagey, Problem 13](https://peterkagey.com/problems/013/)
- [Peter Kagey, My favorite sequences: A261865](https://peterkagey.com/blog/2021/05/my-favorite-sequences-a261865/)
- [OEIS A261865](https://oeis.org/A261865)
-/

@[expose] public section

open Filter
open scoped Topology

namespace Set

/--
The proportion of the elements of `{x ∈ A | x < b}` that lie in `S`, for a set `S` in an order
`β` where all intervals bounded above are finite.
-/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/--
A set `S` has density `α` relative to `A` if its partial densities tend to `α`. For `β = ℕ` and
`A = Set.univ` this is the natural density.
-/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

namespace KageyProblems13

/-- A positive integer multiple of `√k` lies strictly in `(n, n + 1)`. -/
def Hits (k n : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧
    (n : ℝ) < (m : ℝ) * Real.sqrt (k : ℝ) ∧
      (m : ℝ) * Real.sqrt (k : ℝ) < (n : ℝ) + 1

/-- `k` is the least positive radicand that hits `(n, n + 1)`. -/
def IsValue (n k : ℕ) : Prop :=
  0 < k ∧ Hits k n ∧ ∀ r : ℕ, 0 < r → r < k → ¬ Hits r n

/-- The predicted density for the value `j` in OEIS A261865. -/
noncomputable def predictedDensity (j : ℕ) : ℝ :=
  (1 / Real.sqrt (j : ℝ)) *
    ∏ s ∈ (Finset.Ico 2 j).filter Squarefree,
      (1 - 1 / Real.sqrt (s : ℝ))

/--
For every squarefree `j ≥ 2`, the positive indices where `j` is the least successful radicand
have the predicted natural density. The bound `j ≥ 2` is necessary: the value `1` never occurs, but
the product formula gives `1` for `j = 1`.
-/
theorem density_formula (j : ℕ) (hj : 2 ≤ j) (hsq : Squarefree j) :
    {n : ℕ | 0 < n ∧ IsValue n j}.HasDensity (predictedDensity j) := by
  sorry

/--
Peter Kagey's conjectured recursion for the densities. Every value `j` has a natural density `d j`.
If `j` is squarefree and at least two, then `d j` is `1 / √j` times the total density
`1 - ∑ i < j, d i` that is not taken by smaller values. All other values have density zero.
-/
theorem density_recursion :
    ∃ d : ℕ → ℝ, (∀ j, {n : ℕ | 0 < n ∧ IsValue n j}.HasDensity (d j)) ∧
      ∀ j, d j = if 2 ≤ j ∧ Squarefree j then
        (1 / Real.sqrt (j : ℝ)) * (1 - ∑ i ∈ Finset.range j, d i) else 0 := by
  sorry

end KageyProblems13
