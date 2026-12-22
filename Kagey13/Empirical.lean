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

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Distributions.Uniform
public import Kagey13.Defs

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology BigOperators Classical

noncomputable section

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

theorem isProbabilityMeasure_uniformRange {N : ℕ} (hN : N ≠ 0) :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.range N)) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simpa using ENNReal.div_self (Nat.cast_ne_zero.mpr hN) (ENNReal.natCast_ne_top N)

/-- The uniform probability measure on `{0, …, N - 1}`. -/
def uniformRange {N : ℕ} (hN : N ≠ 0) : ProbabilityMeasure ℕ :=
  ⟨Measure.uniformOfFinset (Finset.range N), isProbabilityMeasure_uniformRange hN⟩

theorem toMeasure_uniformRange {N : ℕ} (hN : N ≠ 0) :
    (uniformRange hN : Measure ℕ) = Measure.uniformOfFinset (Finset.range N) := rfl

/-- The empirical probability measure of the first `N` values of a sequence.
At `N = 0` we use a harmless Dirac measure. -/
def empiricalProbabilityMeasure (Y : ℕ → Ω) (N : ℕ) : ProbabilityMeasure Ω :=
  if hN : N = 0 then ⟨Measure.dirac (Y 0), Measure.dirac.isProbabilityMeasure⟩
  else ProbabilityMeasure.map (uniformRange hN) Y

lemma empiricalProbabilityMeasure_ne_zero (Y : ℕ → Ω) {N : ℕ} (hN : N ≠ 0) :
    empiricalProbabilityMeasure Y N = ProbabilityMeasure.map (uniformRange hN) Y := by
  simp [empiricalProbabilityMeasure, hN]

/-- The mass of a measurable set under an empirical measure is its finite frequency. -/
theorem empiricalProbabilityMeasure_apply (Y : ℕ → Ω) {N : ℕ} (hN : N ≠ 0)
    {A : Set Ω} (hA : MeasurableSet A) :
    empiricalProbabilityMeasure Y N A =
      (((Finset.range N).filter fun n => Y n ∈ A).card : ℝ≥0) / N := by
  rw [empiricalProbabilityMeasure_ne_zero Y hN,
    ProbabilityMeasure.map_apply _ (measurable_of_countable Y).aemeasurable hA]
  change ((uniformRange hN : Measure ℕ) (Y ⁻¹' A)).toNNReal = _
  rw [toMeasure_uniformRange, Measure.uniformOfFinset_apply]
  simp [ENNReal.toNNReal_div]

variable [PseudoMetricSpace Ω] [BorelSpace Ω]

/-- Integration against the empirical measure is the corresponding finite average. -/
theorem integral_empiricalProbabilityMeasure
    (Y : ℕ → Ω) {N : ℕ} (hN : N ≠ 0) (f : BoundedContinuousFunction Ω ℂ) :
    ∫ x, f x ∂(empiricalProbabilityMeasure Y N : Measure Ω) =
      (∑ n ∈ Finset.range N, f (Y n)) / (N : ℂ) := by
  rw [empiricalProbabilityMeasure_ne_zero Y hN, ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_of_countable Y).aemeasurable f.continuous.aestronglyMeasurable,
    toMeasure_uniformRange, Measure.uniformOfFinset, integral_finsetSum_measure]
  · simp [integral_smul_measure, Finset.mul_sum, div_eq_inv_mul]
  · intro n _
    refine (integrable_dirac ?_).smul_measure ?_
    · simp
    · simpa using hN

/-- Continuous-test-function convergence of finite orbit averages gives weak convergence of the
empirical probability measures. -/
theorem tendsto_empiricalProbabilityMeasure [CompactSpace Ω]
    (Y : ℕ → Ω) (μ : ProbabilityMeasure Ω)
    (havg : ∀ F : C(Ω, ℂ),
      Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, F (Y n)) / (N : ℂ))
        atTop (𝓝 (∫ x, F x ∂(μ : Measure Ω)))) :
    Tendsto (empiricalProbabilityMeasure Y) atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  intro f
  have h := havg ⟨f, f.continuous⟩
  apply h.congr'
  filter_upwards [eventually_ne_atTop 0] with N hN
  exact (integral_empiricalProbabilityMeasure Y hN f).symm

/-- The finite frequency of a continuity set converges to its limiting probability. -/
theorem tendsto_frequency_of_null_frontier [CompactSpace Ω]
    (Y : ℕ → Ω) (μ : ProbabilityMeasure Ω)
    (havg : ∀ F : C(Ω, ℂ),
      Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, F (Y n)) / (N : ℂ))
        atTop (𝓝 (∫ x, F x ∂(μ : Measure Ω))))
    {A : Set Ω} (hA : MeasurableSet A) (hfront : μ (frontier A) = 0) :
    Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter fun n => Y n ∈ A).card : ℝ) / N)
      atTop (𝓝 ((μ A : ℝ≥0) : ℝ)) := by
  classical
  have hweak := tendsto_empiricalProbabilityMeasure Y μ havg
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hweak hfront
  have hcoe := (NNReal.continuous_coe.tendsto (μ A)).comp hport
  apply hcoe.congr'
  filter_upwards [eventually_ne_atTop 0] with N hN
  simp only [Function.comp_apply]
  rw [empiricalProbabilityMeasure_apply Y hN hA]
  norm_num [NNReal.coe_div]

/-- A continuity-set frequency theorem expressed in the `Set.HasDensity` API. -/
theorem hasDensity_of_tendsto_average [CompactSpace Ω]
    (Y : ℕ → Ω) (μ : ProbabilityMeasure Ω)
    (havg : ∀ F : C(Ω, ℂ),
      Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, F (Y n)) / (N : ℂ))
        atTop (𝓝 (∫ x, F x ∂(μ : Measure Ω))))
    {A : Set Ω} (hA : MeasurableSet A) (hfront : μ (frontier A) = 0)
    (S : Set ℕ) (hS : ∀ n, n ∈ S ↔ Y n ∈ A) :
    S.HasDensity ((μ A : ℝ≥0) : ℝ) := by
  classical
  have hfreq := tendsto_frequency_of_null_frontier Y μ havg hA hfront
  change Tendsto
    (fun N : ℕ => (((S ∩ Set.univ) ∩ Set.Iio N).ncard : ℝ) /
      ((Set.univ ∩ Set.Iio N).ncard : ℝ))
    atTop (𝓝 ((μ A : ℝ≥0) : ℝ))
  apply hfreq.congr'
  filter_upwards with N
  have hfinite : ((S ∩ Set.univ) ∩ Set.Iio N).Finite :=
    (Set.finite_Iio N).subset Set.inter_subset_right
  have hcard :
      ((S ∩ Set.univ) ∩ Set.Iio N).ncard =
        ((Finset.range N).filter fun n => Y n ∈ A).card := by
    rw [Set.ncard_eq_toFinset_card _ hfinite]
    congr 1
    ext n
    simp [hS, and_comm]
  rw [hcard]
  simp

end MeasureTheory
