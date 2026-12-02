import Unbounded
import Mathlib.Tactic

/-! A positive certificate for OEIS A362684. Source sequences by Kevin L. Schwartz
and Christian N. K. Anderson. Formalization by Dom the Developer. -/
namespace A362684Lifetimes
open Finset
private def ds (n : ℕ) := n.divisors.sum id
private theorem ds_mul {a b : ℕ} (h : a.Coprime b) : ds (a*b) = ds a * ds b := h.sum_divisors_mul
private theorem ds_pow {p : ℕ} (e : ℕ) (h : p.Prime) : ds (p^e) = ∑ i ∈ range (e+1), p^i :=
  (ArithmeticFunction.sigma_one_apply _).symm.trans (ArithmeticFunction.sigma_one_apply_prime_pow h)

private theorem eval_step {x m : ℕ} (hn : x ≠ 0) (h : ds (2*x) = m) :
    step x = 4*x+1-m := by
  simp only [step,hn,↓reduceIte]; change 4*x+1-ds (2*x) = _; rw [h]

private theorem step0 : step 15742220288 = 7678441 := by
  have value : ds (2^12 * (7686631^1)) = 62961202712 := by
    rw [ds_mul (a := 2^12) (b := (7686631^1)) (by decide)]
    rw [ds_pow 12 (by norm_num : Nat.Prime 2)]
    rw [ds_pow 1 (by norm_num : Nat.Prime 7686631)]
    norm_num [sum_range_succ]
  calc
    step 15742220288 = 4*15742220288+1-62961202712 := eval_step (by decide) (by
      rw [show 2*15742220288 = (2^12 * (7686631^1)) by decide]; exact value)
    _ = 7678441 := by decide

private theorem step1 : step 7678441 = 6092672 := by
  have value : ds (2^1 * (17^2 * (163^2))) = 24621093 := by
    rw [ds_mul (a := 2^1) (b := (17^2 * (163^2))) (by decide)]
    rw [ds_mul (a := 17^2) (b := (163^2)) (by decide)]
    rw [ds_pow 1 (by norm_num : Nat.Prime 2)]
    rw [ds_pow 2 (by norm_num : Nat.Prime 17)]
    rw [ds_pow 2 (by norm_num : Nat.Prime 163)]
    norm_num [sum_range_succ]
  calc
    step 7678441 = 4*7678441+1-24621093 := eval_step (by decide) (by
      rw [show 2*7678441 = (2^1 * (17^2 * (163^2))) by decide]; exact value)
    _ = 6092672 := by decide

private theorem step2 : step 6092672 = 47089 := by
  have value : ds (2^8 * (47599^1)) = 24323600 := by
    rw [ds_mul (a := 2^8) (b := (47599^1)) (by decide)]
    rw [ds_pow 8 (by norm_num : Nat.Prime 2)]
    rw [ds_pow 1 (by norm_num : Nat.Prime 47599)]
    norm_num [sum_range_succ]
  calc
    step 6092672 = 4*6092672+1-24323600 := eval_step (by decide) (by
      rw [show 2*6092672 = (2^8 * (47599^1)) by decide]; exact value)
    _ = 47089 := by decide

private theorem step3 : step 47089 = 18554 := by
  have value : ds (2^1 * (7^2 * (31^2))) = 169803 := by
    rw [ds_mul (a := 2^1) (b := (7^2 * (31^2))) (by decide)]
    rw [ds_mul (a := 7^2) (b := (31^2)) (by decide)]
    rw [ds_pow 1 (by norm_num : Nat.Prime 2)]
    rw [ds_pow 2 (by norm_num : Nat.Prime 7)]
    rw [ds_pow 2 (by norm_num : Nat.Prime 31)]
    norm_num [sum_range_succ]
  calc
    step 47089 = 4*47089+1-169803 := eval_step (by decide) (by
      rw [show 2*47089 = (2^1 * (7^2 * (31^2))) by decide]; exact value)
    _ = 18554 := by decide

private theorem step4 : step 18554 = 9271 := by
  have value : ds (2^2 * (9277^1)) = 64946 := by
    rw [ds_mul (a := 2^2) (b := (9277^1)) (by decide)]
    rw [ds_pow 2 (by norm_num : Nat.Prime 2)]
    rw [ds_pow 1 (by norm_num : Nat.Prime 9277)]
    norm_num [sum_range_succ]
  calc
    step 18554 = 4*18554+1-64946 := eval_step (by decide) (by
      rw [show 2*18554 = (2^2 * (9277^1)) by decide]; exact value)
    _ = 9271 := by decide

private theorem step5 : step 9271 = 8669 := by
  have value : ds (2^1 * (73^1 * (127^1))) = 28416 := by
    rw [ds_mul (a := 2^1) (b := (73^1 * (127^1))) (by decide)]
    rw [ds_mul (a := 73^1) (b := (127^1)) (by decide)]
    rw [ds_pow 1 (by norm_num : Nat.Prime 2)]
    rw [ds_pow 1 (by norm_num : Nat.Prime 73)]
    rw [ds_pow 1 (by norm_num : Nat.Prime 127)]
    norm_num [sum_range_succ]
  calc
    step 9271 = 4*9271+1-28416 := eval_step (by decide) (by
      rw [show 2*9271 = (2^1 * (73^1 * (127^1))) by decide]; exact value)
    _ = 8669 := by decide

private theorem step6 : step 8669 = 8667 := by
  have value : ds (2^1 * (8669^1)) = 26010 := by
    rw [ds_mul (a := 2^1) (b := (8669^1)) (by decide)]
    rw [ds_pow 1 (by norm_num : Nat.Prime 2)]
    rw [ds_pow 1 (by norm_num : Nat.Prime 8669)]
    norm_num [sum_range_succ]
  calc
    step 8669 = 4*8669+1-26010 := eval_step (by decide) (by
      rw [show 2*8669 = (2^1 * (8669^1)) by decide]; exact value)
    _ = 8667 := by decide

private theorem step7 : step 8667 = 0 := by
  have value : ds (2^1 * (3^4 * (107^1))) = 39204 := by
    rw [ds_mul (a := 2^1) (b := (3^4 * (107^1))) (by decide)]
    rw [ds_mul (a := 3^4) (b := (107^1)) (by decide)]
    rw [ds_pow 1 (by norm_num : Nat.Prime 2)]
    rw [ds_pow 4 (by norm_num : Nat.Prime 3)]
    rw [ds_pow 1 (by norm_num : Nat.Prime 107)]
    norm_num [sum_range_succ]
  calc
    step 8667 = 4*8667+1-39204 := eval_step (by decide) (by
      rw [show 2*8667 = (2^1 * (3^4 * (107^1))) by decide]; exact value)
    _ = 0 := by decide

private theorem prepend {x t : ℕ} (h : 2 < x) (hh : HasLifetime (step x) t) :
    HasLifetime x (t+1) := by
  refine ⟨by omega, ?_, ?_⟩
  · change step^[t+1] x ≤ 2
    rw [Function.iterate_succ_apply]; exact hh.2.1
  · intro j hj
    cases j with
    | zero => change x ≤ 2 at hj; omega
    | succ j =>
      change step^[j+1] x ≤ 2 at hj
      rw [Function.iterate_succ_apply] at hj
      have := hh.2.2 hj; omega

theorem witness_lifetime : HasLifetime 15742220288 8 := by
  apply prepend (by decide)
  rw [step0]
  apply prepend (by decide)
  rw [step1]
  apply prepend (by decide)
  rw [step2]
  apply prepend (by decide)
  rw [step3]
  apply prepend (by decide)
  rw [step4]
  apply prepend (by decide)
  rw [step5]
  apply prepend (by decide)
  rw [step6]
  refine ⟨by decide, ?_, ?_⟩
  · change step 8667 ≤ 2
    rw [step7]; decide
  · intro j hj; by_contra! hh
    have : j = 0 := by omega
    subst j; change 8667 ≤ 2 at hj; omega

theorem first_starters_through_witness {t : ℕ} (ht : t ≤ 8) :
    ∃ x, IsLeast {n : ℕ | HasLifetime n t} x := by
  classical
  have h : ∃ n, HasLifetime n t := by
    by_cases h0 : t=0
    · subst t; exact ⟨1,by decide,by decide,fun _ _ => Nat.zero_le _⟩
    have hs := suffix (k := 8-t) witness_lifetime (by omega)
    have eqn : 8-(8-t)=t := by omega
    exact ⟨_,eqn ▸ hs⟩
  exact ⟨Nat.find h,Nat.find_spec h,fun _ h' => Nat.find_min' h h'⟩

#print axioms first_starters_through_witness
end A362684Lifetimes
