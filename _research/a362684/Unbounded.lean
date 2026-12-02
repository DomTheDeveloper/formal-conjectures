import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-! # First stopping times for OEIS A362684
Source sequence: Kevin L. Schwartz and Christian N. K. Anderson (see OEIS A362681,
A362684). Mathematical work and formalization: Dom the Developer, with Codex.
The final open assertion is a proposition definition. No theorem assumes it globally.
-/
namespace A362684Lifetimes
open Finset
open scoped BigOperators

/-- The proper-factor step, with negative results clipped at zero. -/
def step (x : ℕ) : ℕ :=
  if x = 0 then 0 else 4 * x + 1 - (2 * x).divisors.sum id

def HasLifetime (x t : ℕ) : Prop :=
  0 < x ∧ IsLeast {j : ℕ | step^[j] x ≤ 2} t

/-- The unbounded-lifetimes conjecture. -/
def UnboundedLifetimes : Prop := ∀ b : ℕ, ∃ x t : ℕ, b ≤ t ∧ HasLifetime x t

/-- Each time has a least positive starter. -/
def EveryIndexHasATerm : Prop := ∀ t : ℕ, ∃ x, IsLeast {n : ℕ | HasLifetime n t} x

theorem suffix {x t k : ℕ} (h : HasLifetime x t) (hk : k < t) :
    HasLifetime (step^[k] x) (t-k) := by
  have hmin := h.2.2
  have active : 2 < step^[k] x := by
    by_contra! stop
    exact (Nat.not_le_of_lt hk) (hmin stop)
  refine ⟨by omega, ?_, ?_⟩
  · change step^[t-k] (step^[k] x) ≤ 2
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk.le]
    exact h.2.1
  · intro j hj
    change step^[j] (step^[k] x) ≤ 2 at hj
    rw [← Function.iterate_add_apply] at hj
    have := hmin hj
    omega

theorem unbounded_iff_every_index : UnboundedLifetimes ↔ EveryIndexHasATerm := by
  classical
  constructor
  · intro h b
    have ex : ∃ x, HasLifetime x b := by
      cases b with
      | zero => exact ⟨1, by decide, by decide, fun j _ => Nat.zero_le j⟩
      | succ b =>
        obtain ⟨x,t,hle,ht⟩ := h (b+1)
        have hs := suffix (k := t-(b+1)) ht (by omega)
        have eqn : t-(t-(b+1)) = b+1 := by omega
        exact ⟨_, eqn ▸ hs⟩
    exact ⟨Nat.find ex, Nat.find_spec ex, fun _ h' => Nat.find_min' ex h'⟩
  · intro h b
    obtain ⟨x,hx⟩ := h b
    exact ⟨x,b,le_rfl,hx.1⟩

/-- Every active starter loses at least two units. The four divisors used
in the bound are distinct precisely when the starter exceeds two. -/
theorem step_le_sub_two {x : ℕ} (hx : 2 < x) : step x ≤ x-2 := by
  have h0 : 2*x ≠ 0 := by omega
  have sub : ({1,2,x,2*x} : Finset ℕ) ⊆ (2*x).divisors := by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    apply Nat.mem_divisors.mpr
    refine ⟨?_,h0⟩
    rcases hd with rfl|rfl|rfl|rfl <;> simp
  have bound := Finset.sum_le_sum_of_subset (f := id) sub
  have size : ({1,2,x,2*x} : Finset ℕ).sum id = 1+2+x+2*x := by
    simp [Finset.sum_insert, show 1 ≠ x by omega, show 1 ≠ 2*x by omega,
      show 2 ≠ x by omega, show 2 ≠ 2*x by omega, show x ≠ 2*x by omega]
    omega
  rw [size] at bound
  change 1+2+x+2*x ≤ (2*x).divisors.sum id at bound
  simp only [step, show x ≠ 0 by omega, ↓reduceIte]
  omega

theorem eventually_stops (x : ℕ) : ∃ j : ℕ, step^[j] x ≤ 2 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x ≤ 2
    · exact ⟨0,h⟩
    · have hd := step_le_sub_two (show 2 < x by omega)
      obtain ⟨j,hj⟩ := ih (step x) (by omega)
      exact ⟨j+1, by simpa only [Function.iterate_succ_apply] using hj⟩

theorem terminal_closed {x : ℕ} (h : x ≤ 2) : step x ≤ 2 := by
  interval_cases x <;> decide

theorem terminal_iterates {x : ℕ} (h : x ≤ 2) (k : ℕ) : step^[k] x ≤ 2 := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact terminal_closed ih

/-- An equivalent arithmetic target for a future proof. A single active
value at depth b forces every earlier point of that orbit to be active. -/
theorem unbounded_iff_active_at_every_depth :
    UnboundedLifetimes ↔ ∀ b : ℕ, ∃ x : ℕ, 0 < x ∧ 2 < step^[b] x := by
  classical
  constructor
  · intro h b
    obtain ⟨x,t,ht,hx⟩ := h (b+1)
    refine ⟨x,hx.1,?_⟩
    by_contra! hstop
    have := hx.2.2 hstop
    omega
  · intro h b
    obtain ⟨x,hx,active⟩ := h b
    let ex := eventually_stops x
    let t := Nat.find ex
    have stop : step^[t] x ≤ 2 := Nat.find_spec ex
    refine ⟨x,t,?_,hx,stop,fun _ ht => Nat.find_min' ex ht⟩
    by_contra! hlt
    have ht := terminal_iterates stop (b-t)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le] at ht
    omega

#print axioms step_le_sub_two
#print axioms unbounded_iff_every_index
#print axioms unbounded_iff_active_at_every_depth
end A362684Lifetimes
