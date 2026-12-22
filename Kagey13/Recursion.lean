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

public import Kagey13.Main

@[expose] public section

/-!
# The recursive form of the density formula

Every value of OEIS A261865 is squarefree and at least two. The densities satisfy the recursion
conjectured by Peter Kagey.
-/

open Filter
open scoped Topology

namespace KageyProblems13

/-- Every value of the sequence is squarefree and at least two. -/
theorem IsValue.two_le_and_squarefree {n k : ℕ} (h : IsValue n k) : 2 ≤ k ∧ Squarefree k := by
  obtain ⟨hk, hhit, hmin⟩ := h
  obtain ⟨s, hs, hsk, hsq, hshit⟩ := exists_squarefree_hit_le k n hk hhit
  obtain rfl : s = k := by
    by_contra hne
    exact hmin s hs (lt_of_le_of_ne hsk hne) hshit
  refine ⟨?_, hsq⟩
  by_contra hlt
  obtain rfl : s = 1 := by omega
  exact not_hits_one n hshit

/-- The empty set of natural numbers has density zero. -/
theorem hasDensity_empty : (∅ : Set ℕ).HasDensity 0 := by
  simp [Set.HasDensity, Set.partialDensity]

/-- The total predicted density of the values below `j` telescopes. -/
theorem sum_predictedDensity (j : ℕ) :
    ∑ i ∈ Finset.range j, (if 2 ≤ i ∧ Squarefree i then predictedDensity i else 0) =
      1 - ∏ s ∈ (Finset.Ico 2 j).filter Squarefree, (1 - 1 / Real.sqrt (s : ℝ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hj : 2 ≤ j
    · rw [Finset.prod_filter, Finset.prod_filter, Finset.prod_Ico_succ_top hj]
      by_cases hsq : Squarefree j
      · simp only [hj, hsq, and_self, ite_true, predictedDensity, Finset.prod_filter]
        ring
      · simp [hsq]
    · have h1 : Finset.Ico 2 j = ∅ := Finset.Ico_eq_empty (by omega)
      have h2 : Finset.Ico 2 (j + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      simp [hj, h1, h2]

/-- The densities of all values exist and satisfy Kagey's recursion. -/
theorem density_recursion_solution :
    ∃ d : ℕ → ℝ, (∀ j, {n : ℕ | 0 < n ∧ IsValue n j}.HasDensity (d j)) ∧
      ∀ j, d j = if 2 ≤ j ∧ Squarefree j then
        (1 / Real.sqrt (j : ℝ)) * (1 - ∑ i ∈ Finset.range j, d i) else 0 := by
  refine ⟨fun j => if 2 ≤ j ∧ Squarefree j then predictedDensity j else 0, fun j => ?_,
    fun j => ?_⟩
  · by_cases h : 2 ≤ j ∧ Squarefree j
    · simpa only [h, and_self, ite_true] using density_formula_solution j h.1 h.2
    · have hempty : {n : ℕ | 0 < n ∧ IsValue n j} = ∅ := by
        ext n
        simpa using fun _ hv => h hv.two_le_and_squarefree
      simpa only [h, ite_false, hempty] using hasDensity_empty
  · rw [sum_predictedDensity]
    simp only [sub_sub_cancel]
    rfl

end KageyProblems13
