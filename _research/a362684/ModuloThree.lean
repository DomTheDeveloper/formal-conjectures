import Unbounded

/-! # A modulo-three restriction on every long A362684 orbit
Source sequence: Kevin L. Schwartz and Christian N. K. Anderson.
Formalization: Dom the Developer.
-/
namespace A362684Lifetimes
open Finset

/-- The exponent of two in a positive integer is odd. -/
def OddTwoExponent (n : ℕ) : Prop :=
  ∃ k m : ℕ, Odd m ∧ n = 2^(2*k+1)*m

theorem triple_stops {n : ℕ} (h : 3 ∣ n) : step n ≤ 1 := by
  obtain ⟨k,rfl⟩ := h
  by_cases hk : k=0
  · simp [hk,step]
  have mem (d : ℕ) (hd : d ∣ 6) : d*k ∈ (2*(3*k)).divisors := by
    apply Nat.mem_divisors.mpr
    refine ⟨?_,by omega⟩
    obtain ⟨j,hj⟩ := hd
    exact ⟨j, by calc 2*(3*k) = 6*k := by ring
                        _ = (d*k)*j := by rw [hj]; ring⟩
  have sub : ({k,2*k,3*k,6*k} : Finset ℕ) ⊆ (2*(3*k)).divisors := by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · simpa using mem 1 (by decide)
    · exact mem 2 (by decide)
    · exact mem 3 (by decide)
    · exact mem 6 (by decide)
  have bound := Finset.sum_le_sum_of_subset (f := id) sub
  have val : ({k,2*k,3*k,6*k} : Finset ℕ).sum id = 12*k := by
    simp [Finset.sum_insert,show k ≠ 2*k by omega,show k ≠ 3*k by omega,
      show k ≠ 6*k by omega,show 2*k ≠ 3*k by omega,show 2*k ≠ 6*k by omega,
      show 3*k ≠ 6*k by omega]
    omega
  rw [val] at bound
  change 12*k ≤ (2*(3*k)).divisors.sum id at bound
  simp only [step, show 3*k ≠ 0 by omega, ↓reduceIte]
  omega

private theorem three_dvd_geom (k : ℕ) : 3 ∣ ∑ i ∈ range (2*k+2), (2:ℕ)^i := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+2^(2*k+2),?_⟩
    rw [show 2*(k+1)+2 = (2*k+2+1)+1 by omega,sum_range_succ,sum_range_succ,ht,pow_succ]
    ring

/-- An even exponent of two makes the geometric factor of the divisor sum
divisible by three. -/
private theorem divisible_of_even_exponent {n : ℕ} (ha : 2 < step n) (h : ¬ OddTwoExponent n) :
    3 ∣ (2*n).divisors.sum id := by
  have hn : n ≠ 0 := by rintro rfl; simp [step] at ha
  obtain ⟨v,m,hm,hv⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have he : v = 2*(v/2) := by
    by_contra h'
    exact h ⟨v/2,m,hm,by rwa [show 2*(v/2)+1=v by omega]⟩
  let k := v/2
  have hv' : n = 2^(2*k)*m := by dsimp only [k]; rw [← he]; exact hv
  have h2m : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro hd
    have := (even_iff_two_dvd.mpr hd : Even m)
    exact (Nat.not_even_iff_odd.mpr hm) this)
  have mulid : 2*n=2^(2*k+1)*m := by rw [hv',pow_succ]; ring
  change 3 ∣ ∑ d ∈ (2*n).divisors, d
  rw [mulid,(h2m.pow_left (2*k+1)).sum_divisors_mul,
    ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  exact dvd_mul_of_dvd_left (three_dvd_geom k) _

private theorem advance_of_divisible {n : ℕ} (ha : 2 < step n)
    (dvd : 3 ∣ (2*n).divisors.sum id) : step n % 3 = (n+1)%3 := by
  have hn : n ≠ 0 := by rintro rfl; simp [step] at ha
  obtain ⟨z,hz⟩ := dvd
  simp only [step, hn, ↓reduceIte, hz] at ha ⊢
  omega

private theorem divsum_of_two_mod_three {N : ℕ} (hn : N%3=2) :
    3 ∣ N.divisors.sum id := by
  have each (d : ℕ) (hd : d ∈ N.divisors) : 3 ∣ (d + N/d) := by
    have prod := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    have rem := congrArg (fun a : ℕ => a%3) prod
    change (d*(N/d))%3 = N%3 at rem
    rw [Nat.mul_mod,hn] at rem
    have h₁ := Nat.mod_lt d (by decide : 0<3)
    have h₂ := Nat.mod_lt (N/d) (by decide : 0<3)
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod]
    interval_cases h : d%3 <;> interval_cases j : (N/d)%3 <;> simp_all
  have h := Finset.dvd_sum each
  rw [Finset.sum_add_distrib] at h
  have eq := Nat.sum_div_divisors N id
  change (∑ d ∈ N.divisors, N/d) = N.divisors.sum id at eq
  rw [eq] at h
  change 3 ∣ N.divisors.sum id + N.divisors.sum id at h
  omega

private theorem active_prev {x : ℕ} (h : 2 < step x) : 2 < x := by
  by_contra! hx
  exact (Nat.not_lt_of_ge (terminal_closed hx)) h

/-- A starter where divisibility by three of the divisor sum fails. -/
def ResetStarter (n : ℕ) : Prop :=
  n%3=2 ∧ OddTwoExponent n ∧ ¬ 3 ∣ (2*n).divisors.sum id

private theorem reset_of_exception {n : ℕ} (ha : 2 < step n)
    (h : ¬ 3 ∣ (2*n).divisors.sum id) : ResetStarter n := by
  have hr : n%3≠0 := by
    intro hz
    have := triple_stops (Nat.dvd_of_mod_eq_zero hz)
    omega
  have ho : n%3≠1 := by
    intro hz
    exact h (divsum_of_two_mod_three (show 2*n%3=2 by omega))
  exact ⟨by omega, by by_contra h'; exact h (divisible_of_even_exponent ha h'), h⟩

/-- If the third iterate is active, one of the first two inputs is 2 modulo
three, has odd valuation at two, and has divisor sum of twice the input
nonzero modulo three. -/
theorem reset_in_two {x : ℕ} (h : 2 < step^[3] x) :
    ResetStarter x ∨ ResetStarter (step x) := by
  change 2 < step (step (step x)) at h
  have h2 := active_prev h
  have h1 := active_prev h2
  by_contra! bad
  have d1 : 3 ∣ (2*x).divisors.sum id := by by_contra h'; exact bad.1 (reset_of_exception h1 h')
  have d2 : 3 ∣ (2*step x).divisors.sum id := by by_contra h'; exact bad.2 (reset_of_exception h2 h')
  have a := advance_of_divisible h1 d1
  have b := advance_of_divisible h2 d2
  have ex {y : ℕ} (hy : 2 < step y) : y%3 ≠ 0 := by
    intro e
    have := triple_stops (Nat.dvd_of_mod_eq_zero e)
    omega
  have r0 := ex h1
  have r1 := ex h2
  have r2 := ex h
  omega

/-- It suffices, and is necessary, to construct arbitrarily deep active
iterates starting at a number satisfying all three conditions of ResetStarter. -/
theorem unbounded_iff_reset_starters :
    UnboundedLifetimes ↔ ∀ b : ℕ, ∃ x : ℕ, ResetStarter x ∧ 2 < step^[b] x := by
  rw [unbounded_iff_active_at_every_depth]
  constructor
  · intro hall b
    obtain ⟨x,_,hx⟩ := hall (b+3)
    have early (j : ℕ) (hj : j ≤ b+3) : 2 < step^[j] x := by
      by_contra! h
      have stop := terminal_iterates h (b+3-j)
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj] at stop
      omega
    rcases reset_in_two (early 3 (by omega)) with h | h
    · exact ⟨x,h,early b (by omega)⟩
    · exact ⟨step x,h,by simpa only [Function.iterate_succ_apply] using early (b+1) (by omega)⟩
  · intro hall b
    obtain ⟨x,hx,ha⟩ := hall b
    obtain ⟨k,m,hm,rfl⟩ := hx.2.1
    exact ⟨_, Nat.mul_pos (by positivity) (by obtain ⟨t,ht⟩ := hm; omega),ha⟩

#print axioms unbounded_iff_reset_starters
end A362684Lifetimes
