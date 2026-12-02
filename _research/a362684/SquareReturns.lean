import ModuloThree
import Mathlib.Algebra.BigOperators.ModEq

/-! # Square and twice-square return paths for OEIS A362684
Sequence sources: Kevin L. Schwartz and Christian N. K. Anderson, OEIS A362681 and A362684.
Proof and formalization: Dom the Developer.

* An even positive successor forces the divisor sum of twice its predecessor to
  be odd. After removing powers of two, every divisor of the remaining odd
  integer is odd, so its divisor count is odd. All its prime exponents are even.
* The modulo-three theorem supplies an even state among each pair followed by
  enough active iterates. Applying the parity test to its predecessor forces
  a square or twice a square. Joining such states a step or two apart gives
  the return-path equivalence, with no primality requirement on their roots.
* At an even input 2m with active output, m exceeds 4. The distinct divisors
  1, 2, 4, m, 2m, 4m of 4m bound the successor by m-6. Combining this with
  descent and the modulo-three theorem halves the shifted size x+12 every
  two steps while one subsequent step is still active.

Whether return paths of every length exist remains open.
-/
namespace A362684Lifetimes
open Finset

/-- The two possible shapes of a predecessor of an active even state. -/
def SquareShape (n : ℕ) : Prop := ∃ t : ℕ, n=t^2 ∨ n=2*t^2

private theorem odd_sigma_square {m : ℕ} (hm : Odd m) (hs : Odd (m.divisors.sum id)) :
    IsSquare m := by
  have nz : m ≠ 0 := by obtain ⟨s,hs⟩ := hm; omega
  have eqn := Nat.ModEq.sum (n:=2) (s:=m.divisors) (f:=id) (g:=fun _ => 1) (by
    intro d hd
    have := hm.of_dvd_nat (Nat.mem_divisors.mp hd).1
    simpa [Nat.ModEq, Nat.odd_iff] using this)
  simp only [sum_const,smul_eq_mul,mul_one] at eqn
  change m.divisors.sum id % 2 = m.divisors.card % 2 at eqn
  have cardodd : Odd m.divisors.card := Nat.odd_iff.mpr (eqn ▸ Nat.odd_iff.mp hs)
  rw [Nat.card_divisors nz] at cardodd
  apply Nat.isSquare_iff_even_factorization.mpr
  intro p hp
  by_cases hd : p ∣ m
  · have h := cardodd.of_dvd_nat (Finset.dvd_prod_of_mem (fun i => m.factorization i+1)
        (Nat.mem_primeFactors.mpr ⟨hp,hd,nz⟩))
    rw [Nat.odd_iff] at h
    exact Nat.even_iff.mpr (by omega)
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

theorem square_of_even_successor {x : ℕ} (ha : 0 < step x) (he : Even (step x)) :
    SquareShape x := by
  have nz : x ≠ 0 := by rintro rfl; simp [step] at ha
  obtain ⟨v,m,hm,hx⟩ := Nat.exists_eq_two_pow_mul_odd nz
  have hc : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h; exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h))
  have hp : Odd ((2*x).divisors.sum id) := by
    simp only [step,nz,↓reduceIte] at ha he
    rw [Nat.even_iff] at he
    apply Nat.odd_iff.mpr; omega
  change Odd (∑ d ∈ (2*x).divisors, d) at hp
  rw [show 2*x=2^(v+1)*m by rw [hx]; ring, (hc.pow_left _).sum_divisors_mul] at hp
  obtain ⟨r,hr⟩ := odd_sigma_square hm (hp.of_dvd_nat (dvd_mul_left _ _))
  use 2^(v/2)*r
  by_cases h : v=2*(v/2)
  · left; calc
      x = (2^(v/2))^2*(r*r) := by rw [← pow_mul,hx,hr]; congr 2; omega
      _ = _ := by ring
  · right; calc
      x = 2^(v/2*2+1)*(r*r) := by rw [hx,hr]; congr 2; omega
      _ = _ := by rw [pow_succ,pow_mul]; ring

private theorem earlier_active {x b j : ℕ} (h : 2 < step^[b] x) (hj : j ≤ b) :
    2 < step^[j] x := by
  by_contra! stop
  have := terminal_iterates stop (b-j)
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel hj] at this
  omega

/-- Every pair of consecutive states contains a square or twice a square
whenever the orbit is still active four steps from the first state. -/
theorem square_in_two {x : ℕ} (h : 2 < step^[4] x) :
    SquareShape x ∨ SquareShape (step x) := by
  have E {y : ℕ} (hy : ResetStarter y) : Even y := by
    obtain ⟨k,m,_,hk⟩ := hy.2.1
    rw [hk,pow_succ]; exact even_iff_two_dvd.mpr (by use 2^(2*k)*m; ring)
  have h1 := earlier_active h (j:=1) (by decide)
  have h2 := earlier_active h (j:=2) (by decide)
  change 2 < step x at h1
  change 2 < step (step x) at h2
  rcases reset_in_two (x:=step x) (by exact h) with e | e
  · exact Or.inl (square_of_even_successor (by omega) (E e))
  · exact Or.inr (square_of_even_successor (by omega) (E e))

/-- A path of k links among active square or twice-square states. Each
link follows one or two actual steps of the original iteration. -/
def SquarePath : ℕ → ℕ → Prop
  | 0, x => 2 < x ∧ SquareShape x
  | k+1, x => 2 < x ∧ SquareShape x ∧
      (SquarePath k (step x) ∨ SquarePath k (step (step x)))

private theorem build_path (k x : ℕ) (hs : SquareShape x) (h : 2 < step^[2*k+4] x) :
    SquarePath k x := by
  induction k generalizing x with
  | zero => exact ⟨earlier_active h (j:=0) (by omega),hs⟩
  | succ k ih =>
    refine ⟨earlier_active h (j:=0) (by omega),hs,?_⟩
    have h5 := earlier_active h (j:=5) (by omega)
    rcases square_in_two (x:=step x) h5 with h₁ | h₂
    · left; apply ih _ h₁
      rw [← Function.iterate_succ_apply]
      exact earlier_active h (by omega)
    · right; apply ih _ h₂
      rw [← Function.iterate_succ_apply,← Function.iterate_succ_apply]
      exact earlier_active h (by omega)

private theorem path_active {k x : ℕ} (h : SquarePath k x) : 2 < step^[k] x := by
  induction k generalizing x with
  | zero => exact h.1
  | succ k ih =>
    rcases h.2.2 with h | h
    · exact ih h
    · have hh := ih h
      rw [← Function.iterate_succ_apply,← Function.iterate_succ_apply] at hh
      exact earlier_active hh (by omega)

/-- Unbounded lifetimes are equivalent to paths of every finite length
in the graph supported on the two quadratic families. -/
theorem unbounded_iff_square_paths : UnboundedLifetimes ↔ ∀ k, ∃ x, SquarePath k x := by
  rw [unbounded_iff_active_at_every_depth]
  constructor
  · intro hall k
    obtain ⟨x,_,h⟩ := hall (2*k+5)
    rcases square_in_two (earlier_active h (j:=4) (by omega)) with hs | hs
    · exact ⟨x,build_path k x hs (earlier_active h (by omega))⟩
    · refine ⟨step x,build_path k _ hs ?_⟩
      rw [← Function.iterate_succ_apply]; exact h
  · intro hall k
    obtain ⟨x,h⟩ := hall k
    have := earlier_active (path_active h) (j:=0) (by omega)
    exact ⟨x,by change 2<x at this; omega,path_active h⟩

/-- An active output from an even input 2m is at most m-6. -/
theorem even_step_bound {x : ℕ} (he : Even x) (h : 2 < step x) :
    2 * step x + 12 ≤ x := by
  obtain ⟨m,hm⟩ := he
  have hx : x=2*m := by omega
  clear hm
  subst x
  by_cases sm : m ≤ 4
  · interval_cases m <;> exfalso <;> revert h <;> decide
  have nn : 2*(2*m) ≠ 0 := by omega
  have sub : ({1,2,4,m,2*m,4*m} : Finset ℕ) ⊆ (2*(2*m)).divisors := by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    apply Nat.mem_divisors.mpr
    refine ⟨?_,nn⟩
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
    · simp
    · simp
    · use m; ring
    · use 4; ring
    · simp
    · convert dvd_refl (4*m) using 1; ring
  have lower := Finset.sum_le_sum_of_subset (f:=id) sub
  have sumid : ({1,2,4,m,2*m,4*m} : Finset ℕ).sum id = 7+7*m := by
    simp [Finset.sum_insert, show 1≠m by omega,
      show 1≠2*m by omega,show 1≠4*m by omega,show 2≠m by omega,
      show 2≠2*m by omega,show 2≠4*m by omega,show 4≠m by omega,
      show 4≠2*m by omega,show 4≠4*m by omega,show m≠2*m by omega,
      show m≠4*m by omega,show 2*m≠4*m by omega]; omega
  rw [sumid] at lower
  change 7+7*m ≤ (2*(2*m)).divisors.sum id at lower
  simp only [step,show 2*m ≠ 0 by omega,↓reduceIte] at h ⊢
  omega

private theorem pair_shrinks {x : ℕ} (h : 2 < step^[3] x) : 2*step^[2] x+12 ≤ x := by
  have h0 := earlier_active h (j:=0) (by decide)
  have h1 := earlier_active h (j:=1) (by decide)
  have h2 := earlier_active h (j:=2) (by decide)
  change 2 < x at h0
  change 2 < step x at h1
  change 2 < step (step x) at h2
  change 2*step (step x)+12 ≤ x
  have ev {y : ℕ} (hr : ResetStarter y) : Even y := by
    obtain ⟨k,m,_,hk⟩ := hr.2.1
    rw [hk,pow_succ]; exact even_iff_two_dvd.mpr (by use 2^(2*k)*m; ring)
  rcases reset_in_two h with h | h
  · have := even_step_bound (ev h) h1
    have := step_le_sub_two h1
    omega
  · have := even_step_bound (ev h) h2
    have := step_le_sub_two h0
    omega

/-- The shifted size halves at least once per two steps, while the next
iterate after the selected segment is still active. -/
theorem pair_decay (k x : ℕ) (h : 2 < step^[2*k+1] x) :
    2^k * (step^[2*k] x + 12) ≤ x + 12 := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    let y := step^[2] x
    have shift (i : ℕ) : step^[i] y = step^[i+2] x := by
      exact (Function.iterate_add_apply step i 2 x).symm
    have h3 := earlier_active h (j:=3) (by omega)
    have sh := pair_shrinks h3
    have hh : 2 < step^[2*k+1] y := by
      rw [shift]; exact h
    have ih' := ih y hh
    rw [shift] at ih'
    have e : 2*(k+1)=2*k+2 := by omega
    rw [e,pow_succ]
    change 2*y+12 ≤ x at sh
    nlinarith only [ih',sh]

/-- Every starter of lifetime at least 2k+2 satisfies x+12 ≥ 17·2^k. -/
theorem starter_exponential_bound {x t k : ℕ} (ht : HasLifetime x t) (hk : 2*k+2 ≤ t) :
    17*2^k ≤ x+12 := by
  have h : 2 < step^[2*k+1] x := by
    by_contra! stop
    have := ht.2.2 stop
    omega
  have ha := earlier_active h (j:=2*k) (by omega)
  have drop := step_le_sub_two ha
  rw [Function.iterate_succ_apply'] at h
  have five : 17 ≤ step^[2*k] x + 12 := by omega
  exact (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (2^k) five :
    17*2^k ≤ 2^k*(step^[2*k] x+12)) |>.trans (pair_decay k x (by rwa [Function.iterate_succ_apply']))

#print axioms starter_exponential_bound

#print axioms unbounded_iff_square_paths
end A362684Lifetimes
