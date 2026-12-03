import SquareReturns
/-! # Predecessors of even squares in the A362684 iteration

Sequence sources: Kevin L. Schwartz and Christian N. K. Anderson (OEIS A362681/A362684).
Proof and formalization: Dom the Developer.

* Write F for the clipped proper-factor step. If F(x) = s², s is even and
  F(s²) > 2, then x = 2r². There is a prime p ≡ 1 mod 3 with
  vₚ(r) ≡ 2 mod 3. In particular p⁴ divides x.
* The parity lemma in SquareReturns gives x = r² or x = 2r². Multiples of
  three have successor at most one. Thus neither r nor s is divisible by three.
  Since s² > 2, subtraction in the step formula is exact.
* If x = r², the exponent of two in 2x is odd, so the geometric sum for two
  in σ(2x) vanishes modulo three. Then F(x) ≡ r² + 1 ≡ 2 mod 3, impossible.
* If x = 2r², reducing s² + σ((2r)²) = 8r² + 1 modulo three gives
  σ((2r)²) ≡ 2. At least one prime-power factor of this divisor sum is
  2 modulo three, since the residues 0 and 1 are closed under multiplication.
* For a prime p with exponent e in 2r, its factor is 1+p+⋯+p^(2e).
  For p ≡ 0 or 2 mod 3 this is 1 modulo three. For p ≡ 1 mod 3 it is
  2e+1, which is 2 modulo three exactly when e ≡ 2 mod 3. Such a p is odd,
  so its exponent in r is e, and p⁴ divides 2r².
-/
namespace A362684Lifetimes
open Finset
private theorem nonzero_sq {n : ℕ} (hn : ¬ 3 ∣ n) : (n : ZMod 3)^2 = 1 := by
  have h : (n : ZMod 3) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hn
  exact (by decide : ∀ x : ZMod 3, x ≠ 0 → x^2=1) _ h
private theorem active_raw {n s : ℕ} (hit : step n = s^2) (live : 2 < step (s^2)) :
    (s:ZMod 3)^2 + ((2*n).divisors.sum id : ℕ) = 4*(n:ZMod 3)+1 := by
  have ha : 2 < s^2 := by by_contra! h; exact (terminal_closed h).not_gt live
  have hn : n ≠ 0 := by rintro rfl; simp [step] at hit; omega
  simp only [step,hn,↓reduceIte] at hit
  have h : s^2 + (2*n).divisors.sum id = 4*n+1 := by omega
  exact_mod_cast congrArg (fun x : ℕ => (x : ZMod 3)) h
private theorem geom_two {p e : ℕ}
    (h : (∑ i ∈ range (2*e+1), (p:ZMod 3)^i) = 2) :
    p%3=1 ∧ e%3=2 := by
  have cp := ZMod.natCast_mod p 3
  have ce := ZMod.natCast_mod e 3
  have tr := Nat.mod_lt p (by decide : 0<3)
  interval_cases hp : p%3
  · have hz : (p:ZMod 3)=0 := by exact cp.symm
    rw [hz, sum_range_succ'] at h
    simp at h
    exact False.elim ((by decide : ¬(1:ZMod 3)=2) h)
  · have ho : (p:ZMod 3)=1 := by exact cp.symm
    simp [ho] at h
    refine ⟨rfl,?_⟩
    have tr' := Nat.mod_lt e (by decide : 0<3)
    rw [← ce] at h
    interval_cases he : e%3 <;> norm_num [he] at *
    · exact (by decide : ¬ (1:ZMod 3)=2) h
    · exact (by decide : ¬ (3:ZMod 3)=2) h
  · have ht : (p:ZMod 3)=2 := by exact cp.symm
    have g := geom_sum_mul (p:ZMod 3) (2*e+1)
    rw [h,ht,pow_succ,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow] at g
    exact False.elim ((by decide : ¬ (2:ZMod 3)*(2-1)=1*2-1) g)

private theorem member_two {ι : Type*} (t : Finset ι) (f : ι → ZMod 3)
    (h : ∏ p ∈ t, f p = 2) : ∃ p ∈ t, f p = 2 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp at h; exact False.elim ((by decide : ¬ (1:ZMod 3)=2) h)
  | @insert a t ha ih =>
    rw [prod_insert ha] at h
    rcases (by decide : ∀ x y : ZMod 3, x*y=2 → x=2 ∨ y=2) _ _ h with ha'|ht
    · exact ⟨a,mem_insert_self _ _,ha'⟩
    · obtain ⟨p,hp,hp'⟩ := ih ht
      exact ⟨p,mem_insert_of_mem hp,hp'⟩

theorem fourth_power_needed {r s : ℕ} (hit : step (2*r^2) = s^2)
    (live : 2 < step (s^2)) :
    ∃ p ∈ r.primeFactors, p%3=1 ∧ r.factorization p%3=2 := by
  have hs : ¬ 3 ∣ s := fun h => by
    have hh := triple_stops (dvd_pow h (by decide : 2 ≠ 0)); omega
  have hr : ¬ 3 ∣ r := fun h => by
    have d := dvd_mul_of_dvd_right (dvd_pow h (by decide : 2 ≠ 0)) 2
    have hh := triple_stops d
    rw [hit] at hh
    have := terminal_closed (show s^2 ≤ 2 by omega)
    omega
  have rn : r ≠ 0 := by rintro rfl; simp at hr
  have rr : 2*r ≠ 0 := by positivity
  have eqn := active_raw hit live
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at eqn
  rw [nonzero_sq hs,nonzero_sq hr] at eqn
  let w := 2*r
  have ew : 2*(2*r^2)=w^2 := by dsimp [w]; ring
  simp only [ew, id_eq] at eqn
  rw [← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ rr)] at eqn
  push_cast at eqn
  simp only [Nat.primeFactors_pow _ (by decide : 2 ≠ 0),Nat.factorization_pow,Finsupp.smul_apply,
    smul_eq_mul,mul_one] at eqn
  have hp2 : (∏ p ∈ w.primeFactors, ∑ i ∈ range (2*w.factorization p+1), (p:ZMod 3)^i) = 2 := by
    exact (by decide : ∀ x : ZMod 3, 1+x=4*(2*1)+1 → x=2) _ eqn
  obtain ⟨p,hp,h⟩ := member_two _ _ hp2
  obtain ⟨h1,h2⟩ := geom_two h
  have pne : p ≠ 2 := by rintro rfl; contradiction
  have ep : w.factorization p = r.factorization p := by
    dsimp [w]
    rw [Nat.factorization_mul (by decide) rn,Finsupp.add_apply,Nat.Prime.factorization Nat.prime_two]
    simp [pne]
  refine ⟨p,?_,h1,ep ▸ h2⟩
  have pf := Nat.mem_primeFactors.mp hp
  apply Nat.mem_primeFactors.mpr
  refine ⟨pf.1,?_,rn⟩
  exact (pf.1.dvd_mul.mp pf.2.1).resolve_left (fun h => pne ((Nat.prime_dvd_prime_iff_eq pf.1 Nat.prime_two).mp h))
theorem square_cannot_follow_square {r s : ℕ} (hit : step (r^2) = s^2)
    (live : 2 < step (s^2)) : False := by
  have hs : ¬ 3 ∣ s := fun h => by
    have hh := triple_stops (dvd_pow h (by decide : 2 ≠ 0)); omega
  have hr : ¬ 3 ∣ r := fun h => by
    have hh := triple_stops (dvd_pow h (by decide : 2 ≠ 0))
    rw [hit] at hh
    have := terminal_closed (show s^2 ≤ 2 by omega)
    omega
  have rn : r ≠ 0 := by rintro rfl; simp at hr
  obtain ⟨a,m,hm,rr⟩ := Nat.exists_eq_two_pow_mul_odd rn
  have cop := Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_even_iff_odd.mpr hm ∘ even_iff_two_dvd.mpr)
  have ew : 2*r^2=2^(2*a+1)*m^2 := by rw [rr,mul_pow,show 2*a+1=a*2+1 by omega,pow_succ (2:ℕ) (a*2),pow_mul]; ring
  have eqn := active_raw hit live
  simp only [Nat.cast_pow,nonzero_sq hs,nonzero_sq hr,id_eq,ew] at eqn
  rw [((cop.pow_left _).pow_right _).sum_divisors_mul,
    ← ArithmeticFunction.sigma_one_apply,ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two] at eqn
  push_cast at eqn
  have g := geom_sum_mul (2:ZMod 3) (2*a+1+1)
  rw [show 2*a+1+1=2*(a+1) by omega,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow] at g
  have gz : (∑ i ∈ range (2*a+1+1), (2:ZMod 3)^i) = 0 := by
    rw [show 2*a+1+1=2*(a+1) by omega]
    simpa only [show (2:ZMod 3)-1=1 by decide,mul_one,sub_self] using g
  rw [gz,zero_mul,add_zero] at eqn
  exact (by decide : ¬ (1:ZMod 3)=4*1+1) eqn
/-- An even square with an active successor can be reached only from twice
a square. Some prime that is 1 modulo 3 occurs in that square's root
with exponent 2 modulo 3. In particular its fourth power divides the input. -/
theorem predecessor_of_even_square {x s : ℕ} (he : Even s) (hit : step x = s^2)
    (live : 2 < step (s^2)) :
    ∃ r p : ℕ, x=2*r^2 ∧ p.Prime ∧ p%3=1 ∧ r.factorization p%3=2 ∧ p^4 ∣ x := by
  have ha : 2 < s^2 := by by_contra! h; exact (terminal_closed h).not_gt live
  have pos : 0 < step x := by rw [hit]; omega
  have ev : Even (step x) := hit ▸ he.pow_of_ne_zero (by decide : 2 ≠ 0)
  have shape := square_of_even_successor pos ev
  obtain ⟨r,hs|hs⟩ := shape
  · exact (square_cannot_follow_square (hs ▸ hit) live).elim
  · obtain ⟨p,hm,hp,hr⟩ := fourth_power_needed (hs ▸ hit) live
    have rn := (Nat.mem_primeFactors.mp hm).2.2
    have pp := (Nat.mem_primeFactors.mp hm).1
    have d : p^2 ∣ r := (pp.pow_dvd_iff_le_factorization rn).mpr (by omega)
    obtain ⟨t,ht⟩ := d
    exact ⟨r,p,hs,pp,hp,hr,2*t^2,by rw [hs,ht]; ring⟩
#print axioms predecessor_of_even_square
#print axioms square_cannot_follow_square
#print axioms fourth_power_needed
end A362684Lifetimes
