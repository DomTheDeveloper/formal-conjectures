import Unbounded

/-! # Consecutive prime-square steps in A362684
Sequence sources: Kevin L. Schwartz and Christian N. K. Anderson.
Proof and formalization: Dom the Developer.

Write F for the clipped proper-factor step. We bound the initial prime in a
chain F(u p²) = v q², F(v q²) = w r² for fixed powers of two u, v,
uniformly over every power of two w and positive integer r. If v or w
is a square, a difference of squares bounds p or q. Otherwise v*w is
a square, and elimination modulo p bounds p. Thus bounding the first
two exponents bounds the entire lifetime of such starters. For u=v=w=2
there is no such chain. Arbitrarily long lifetimes in general remain open.

Sequence definitions: https://oeis.org/A362681 and https://oeis.org/A362684.
The imported file defines the step, lifetime and active-iterate equivalence.
-/
namespace A362684Lifetimes
namespace SquareChains
open Finset

/-- Difference of squares gives a bounded integer d measuring p minus k*r.
Elimination modulo p gives the positive multiple of p in the conclusion. -/
theorem quadratic_chain_divisor {p q r A B v w k : ℤ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 ≤ r)
    (hA : 2 ≤ A) (hB : 2 ≤ B) (hv : 1 ≤ v) (hk : 0 ≤ k)
    (hsq : k^2 = v*w)
    (h₁ : p^2 = A*p+(A-1)+v*q^2)
    (h₂ : q^2 = B*q+(B-1)+w*r^2) :
    let C := A-1+v*(B-1)
    let d := p-k*r
    0 < d ∧ d ≤ A+v*B+C ∧ p ∣ (v*B^2*(A-1)+(d^2+C)^2) := by
  let C := A-1+v*(B-1)
  let d := p-k*r
  change 0 < d ∧ d ≤ A+v*B+C ∧ p ∣ (v*B^2*(A-1)+(d^2+C)^2)
  have hC : 0 ≤ C := by dsimp [C]; nlinarith [mul_nonneg (show 0 ≤ v by omega) (show 0 ≤ B-1 by omega)]
  have eq : d*(p+k*r)=A*p+v*B*q+C := by
    dsimp [d,C]
    linear_combination h₁ + v*h₂ - r^2*hsq
  have hpos : 0 < A*p+v*B*q+C := by positivity
  have hkr : 0 ≤ k*r := by positivity
  have hd : 0 < d := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ p+k*r by omega)
    omega
  have hqp : q ≤ p := by
    by_contra! bad
    have hlt := mul_self_lt_mul_self (show 0 ≤ p by omega) bad
    have hlow := mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg q)
    nlinarith [mul_nonneg (show 0 ≤ A by omega) hp.le]
  have hdp : d*p ≤ (A+v*B+C)*p := by
    have := mul_nonneg hd.le hkr
    have := mul_le_mul_of_nonneg_left hqp (show 0 ≤ v*B by positivity)
    have := mul_nonneg hC (show 0 ≤ p-1 by omega)
    nlinarith only [eq, ‹0 ≤ d*(k*r)›, ‹v*B*q ≤ v*B*p›, ‹0 ≤ C*(p-1)›]
  refine ⟨hd, le_of_mul_le_mul_right hdp hp, ?_⟩
  let T := 2*d-A
  let K := d^2+C
  have lin : v*B*q = T*p-K := by
    change v*B*q=(2*d-A)*p-(d^2+C)
    have de : k*r=p-d := by dsimp [d]; ring
    rw [de] at eq
    linarith only [eq]
  have sqeq : (v*B*q)^2 = (T*p-K)^2 := congrArg (fun z : ℤ => z^2) lin
  change p ∣ v*B^2*(A-1)+K^2
  use (v*B^2-T^2)*p + (2*T*K-v*B^2*A)
  linear_combination -(v*B^2)*h₁ - sqeq

/-- The two quadratic equations at scale two have no positive integral
solution. For r ≥ 24 they force 2r+8 < p < 2r+9. -/
theorem no_double_two {p q r : ℤ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (e₁ : p^2 = 7*p+6+2*q^2) (e₂ : q^2 = 7*q+6+2*r^2) : False := by
  by_cases large : 24 ≤ r
  · have lo : 9*r < 7*q := by
      by_contra! h
      have hh := mul_self_le_mul_self (show 0 ≤ 7*q by omega) h
      nlinarith [sq_nonneg r]
    have hi : 7*q < 11*r := by
      by_contra! h
      have hprod := mul_nonneg (show 0 ≤ 7*q-11*r by omega)
        (show 0 ≤ 7*q+11*r-49 by omega)
      nlinarith [mul_nonneg (show 0 ≤ r-24 by omega) (show 0 ≤ 23*r+13 by omega)]
    by_cases small : p ≤ 2*r+8
    · have hh := mul_nonneg (show 0 ≤ 2*r+8-p by omega) (show 0 ≤ 2*r+8+p-7 by omega)
      nlinarith only [hh,e₁,e₂,lo]
    · have hh := mul_nonneg (show 0 ≤ p-(2*r+9) by omega) (show 0 ≤ 2*r+9+p-7 by omega)
      nlinarith only [hh,e₁,e₂,hi]
  · have qlt : q ≤ 40 := by
      by_contra! h
      have hh := mul_nonneg (show 0 ≤ q-41 by omega) (show 0 ≤ q+34 by omega)
      nlinarith [mul_nonneg (show 0 ≤ 23-r by omega) (show 0 ≤ 23+r by omega)]
    have plt : p ≤ 65 := by
      by_contra! h
      have hh := mul_nonneg (show 0 ≤ p-66 by omega) (show 0 ≤ p+59 by omega)
      nlinarith [mul_nonneg (show 0 ≤ 40-q by omega) (show 0 ≤ 40+q by omega)]
    have possible : ∀ i : Fin 24, ∀ j : Fin 41, ∀ k : Fin 66,
        (0 < i.val ∧ 0 < j.val ∧ 0 < k.val ∧
         j.val^2 = 7*j.val+6+2*i.val^2 ∧ k.val^2 = 7*k.val+6+2*j.val^2) → False := by
      decide +kernel
    apply possible ⟨r.toNat,by omega⟩ ⟨q.toNat,by omega⟩ ⟨p.toNat,by omega⟩
    dsimp only
    zify
    simpa only [show (r.toNat : ℤ)=r by omega,show (q.toNat : ℤ)=q by omega,
      show (p.toNat : ℤ)=p by omega]
      using (show 0<r ∧ 0<q ∧ 0<p ∧ q^2=7*q+6+2*r^2 ∧ p^2=7*p+6+2*q^2 from
        ⟨hr,hq,hp,e₂,e₁⟩)

private theorem square_step {a p y : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hy : 0 < y) (hstep : step (2^a*p^2)=y) :
    (p:ℤ)^2 = (4*(2:ℤ)^a-1)*p+(4*(2:ℤ)^a-2)+y := by
  have hc := ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hodd)).pow_left (a+1)
  have hs : (2*(2^a*p^2)).divisors.sum id = (4*2^a-1)*(p^2+p+1) := by
    change (∑ d ∈ (2*(2^a*p^2)).divisors, d) = _
    rw [show 2*(2^a*p^2)=2^(a+1)*p^2 by ring,(hc.pow_right 2).sum_divisors_mul,
      ← ArithmeticFunction.sigma_one_apply, ← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two,
      ArithmeticFunction.sigma_one_apply_prime_pow hp]
    have tg : (∑ i ∈ range (a+1+1), (2:ℕ)^i)+1=4*2^a := by
      clear hc hstep
      induction a with
      | zero => decide
      | succ a ih => rw [sum_range_succ (n:=a+1+1),add_right_comm,ih]; ring
    rw [show (∑ i ∈ range (a+1+1), (2:ℕ)^i) = 4*2^a-1 by omega]
    congr 1
    simp [sum_range_succ]
    ring
  have hp0 := hp.pos
  have hn : 2^a*p^2≠0 := by positivity
  simp only [step,hn,↓reduceIte,hs] at hstep
  have e : y+(4*2^a-1)*(p^2+p+1)=4*(2^a*p^2)+1 := by omega
  have hpos : 1 ≤ 4*(2:ℕ)^a := by
    have ht : 0 < (2:ℕ)^a := by positivity
    omega
  zify [hpos] at e
  linear_combination -e

/-- An explicit upper bound when the two destination scales have square
product. Only the first two odd roots need to be prime. -/
theorem scaled_chain_bound {a b w k p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hw : 0<w) (hr : 0<r)
    (hsq : k^2=2^b*w)
    (h₁ : step (2^a*p^2)=2^b*q^2) (h₂ : step (2^b*q^2)=w*r^2) :
    let A := 4*(2:ℤ)^a-1
    let B := 4*(2:ℤ)^b-1
    let v := (2:ℤ)^b
    let C := A-1+v*(B-1)
    let D := A+v*B+C
    (p:ℤ) ≤ v*B^2*(A-1)+(D^2+C)^2 := by
  dsimp only
  have hqpos := hq.pos
  have e₁ := square_step hp hp2 (by positivity) h₁
  have e₂ := square_step hq hq2 (by positivity) h₂
  push_cast at e₁ e₂
  have va : (1:ℤ)≤2^a := one_le_pow₀ (by decide)
  have vb : (1:ℤ)≤2^b := one_le_pow₀ (by decide)
  have hs : (k:ℤ)^2=(2:ℤ)^b*w := by exact_mod_cast hsq
  obtain ⟨hd,hdle,hdiv⟩ := quadratic_chain_divisor
    (show 0<(p:ℤ) by exact_mod_cast hp.pos) (show 0<(q:ℤ) by positivity)
    (show 0≤(r:ℤ) by positivity)
    (A:=4*(2:ℤ)^a-1) (B:=4*(2:ℤ)^b-1) (by omega) (by omega)
    vb (show 0≤(k:ℤ) by positivity) hs (by linarith only [e₁]) (by linarith only [e₂])
  have hA : 0 < 4*(2:ℤ)^a-1-1 := by omega
  have hB : 0 < 4*(2:ℤ)^b-1 := by omega
  have hBm : 0 < 4*(2:ℤ)^b-1-1 := by omega
  apply le_trans (Int.le_of_dvd (by positivity) hdiv)
  gcongr

/-- No positive r can finish such a two-step chain at scale two. -/
theorem no_twice_prime_square_chain {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hr : 0<r)
    (h₁ : step (2*p^2)=2*q^2) : step (2*q^2) ≠ 2*r^2 := by
  intro h₂
  have e₁ := square_step (a:=1) (y:=2*q^2) hp hp2 (by have := hq.pos; positivity) (by simpa using h₁)
  have e₂ := square_step (a:=1) (y:=2*r^2) hq hq2 (by positivity) (by simpa using h₂)
  apply no_double_two (by exact_mod_cast hp.pos : 0 < (p:ℤ)) (by exact_mod_cast hq.pos : 0 < (q:ℤ))
    (by exact_mod_cast hr : 0<(r:ℤ))
  · push_cast at e₁; linarith only [e₁]
  · push_cast at e₂; linarith only [e₂]

/-- A square destination turns the single-step equation into a product
of two positive integer factors of a constant. -/
private theorem square_destination {p s A : ℤ} (hp : 0 < p) (hs : 0 ≤ s) (hA : 2 ≤ A)
    (e : p^2 = A*p + (A-1) + s^2) : p ≤ A^2 + 4*(A-1) := by
  have gt : A < p := by
    by_contra! h
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h), sq_nonneg s]
  have small : 0 < 2*p-A-2*s := by
    by_contra! bad
    have h := mul_nonpos_of_nonpos_of_nonneg bad (show 0 ≤ 2*p-A+2*s by omega)
    nlinarith [sq_nonneg A]
  have hh := mul_nonneg (show 0 ≤ (2*p-A-2*s)-1 by omega)
    (show 0 ≤ 2*p-A+2*s by omega)
  nlinarith

/-- For fixed first and second exponents a,b there is a uniform bound on the
initial prime, even as the final exponent c and final positive root r vary. -/
theorem bounded_for_all_destination_scales (a b : ℕ) :
    ∃ M : ℤ, ∀ {p q r c : ℕ}, p.Prime → q.Prime → p ≠ 2 → q ≠ 2 → 0 < r →
      step (2^a*p^2) = 2^b*q^2 → step (2^b*q^2) = 2^c*r^2 → (p:ℤ) ≤ M := by
  let A := 4*(2:ℤ)^a-1
  let v := (2:ℤ)^b
  let B := 4*v-1
  let C := A-1+v*(B-1)
  let D := A+v*B+C
  let Q := B^2+4*(B-1)
  refine ⟨max (max (A^2+4*(A-1)) (A-1+v*Q^2)) (v*B^2*(A-1)+(D^2+C)^2), ?_⟩
  intro p q r c hp hq hp2 hq2 hr h₁ h₂
  have va : (1:ℤ)≤2^a := one_le_pow₀ (by decide)
  have vb : 1 ≤ v := one_le_pow₀ (by decide)
  have hA : 2 ≤ A := by dsimp [A]; omega
  have hB : 2 ≤ B := by dsimp [B]; omega
  have hpz : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have hqz : 0 < (q:ℤ) := by exact_mod_cast hq.pos
  have eq₁ := square_step hp hp2 (by have := hq.pos; positivity) h₁
  have eq₂ := square_step hq hq2 (by positivity) h₂
  push_cast at eq₁ eq₂
  have e₁ : (p:ℤ)^2 = A*p+(A-1)+v*q^2 := by dsimp [A,v]; linarith only [eq₁]
  have e₂ : (q:ℤ)^2 = B*q+(B-1)+(2:ℤ)^c*r^2 := by dsimp [B,v]; linarith only [eq₂]
  by_cases hb : b%2=0
  · apply le_trans _ ((le_max_left _ _).trans (le_max_left _ _))
    apply square_destination hpz (s:=(2:ℤ)^(b/2)*q) (by positivity) hA
    have hv : v=((2:ℤ)^(b/2))^2 := by
      dsimp [v]; rw [← pow_mul]; congr 1; omega
    rw [hv] at e₁
    linear_combination e₁
  by_cases hc : c%2=0
  · apply le_trans _ ((le_max_right _ _).trans (le_max_left _ _))
    have hw : (2:ℤ)^c=((2:ℤ)^(c/2))^2 := by rw [← pow_mul]; congr 1; omega
    have qle : (q:ℤ) ≤ Q := by
      apply square_destination hqz (s:=(2:ℤ)^(c/2)*r) (by positivity) hB
      rw [hw] at e₂
      linear_combination e₂
    have gt : A < (p:ℤ) := by
      by_contra! bad
      nlinarith [mul_nonneg hpz.le (sub_nonneg.mpr bad),
        mul_nonneg (show 0 ≤ v by omega) (sq_nonneg (q:ℤ))]
    have hqq : v*(q:ℤ)^2 ≤ v*Q^2 := by gcongr
    have hprod := mul_nonneg hpz.le (show 0 ≤ (p:ℤ)-A-1 by omega)
    nlinarith only [hprod,hqq,e₁]
  · apply le_trans _ (le_max_right _ _)
    apply scaled_chain_bound (k:=2^((b+c)/2)) hp hq hp2 hq2 (by positivity) hr _ h₁ h₂
    rw [← pow_mul,← pow_add]
    congr 1
    omega

private theorem lifetime_le_start {x t : ℕ} (hx : HasLifetime x t) : t ≤ x := by
  induction x using Nat.strong_induction_on generalizing t with
  | h x ih =>
    by_cases ht : t ≤ 1
    · have := hx.1; omega
    have active : 2 < x := by
      by_contra! h
      exact (show ¬ t ≤ 0 by omega) (hx.2.2 (show step^[0] x ≤ 2 from h))
    have dec := step_le_sub_two active
    have tail := suffix (k:=1) hx (by omega)
    have := ih (step x) (by omega) (by simpa using tail)
    omega

/-- A bounded choice of the first two exponents bounds the entire lifetime
for every starter whose first three states have these shapes. There are no
restrictions at all on the shape of the later orbit. -/
theorem bounded_lifetimes_of_square_prefix (K : ℕ) :
    ∃ L : ℕ, ∀ {a b c p q r t : ℕ}, a ≤ K → b ≤ K →
      p.Prime → q.Prime → p ≠ 2 → q ≠ 2 → 0 < r →
      step (2^a*p^2) = 2^b*q^2 → step (2^b*q^2) = 2^c*r^2 →
      HasLifetime (2^a*p^2) t → t ≤ L := by
  classical
  let bound (ij : Fin (K+1) × Fin (K+1)) : ℕ :=
    2^ij.1.val*(Classical.choose (bounded_for_all_destination_scales ij.1.val ij.2.val)).toNat^2
  refine ⟨Finset.univ.sup bound, ?_⟩
  intro a b c p q r t ha hb hp hq hp2 hq2 hr h₁ h₂ ht
  let ij : Fin (K+1) × Fin (K+1) := (⟨a, by omega⟩, ⟨b, by omega⟩)
  have h := Classical.choose_spec (bounded_for_all_destination_scales a b) hp hq hp2 hq2 hr h₁ h₂
  have pn : p ≤ (Classical.choose (bounded_for_all_destination_scales a b)).toNat := by omega
  apply (lifetime_le_start ht).trans
  apply le_trans _ (Finset.le_sup (f:=bound) (Finset.mem_univ ij))
  change 2^a*p^2 ≤ 2^a*(Classical.choose (bounded_for_all_destination_scales a b)).toNat^2
  gcongr

#print axioms bounded_lifetimes_of_square_prefix

#print axioms bounded_for_all_destination_scales

#print axioms scaled_chain_bound
#print axioms no_twice_prime_square_chain

end SquareChains
end A362684Lifetimes
