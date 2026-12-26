import GLCJetDiagonalRecurrence

/-! Finite evaluation by total degree, in an arbitrary nilpotent ideal. -/
namespace GLCJet.Translation
noncomputable section
open Finset
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
variable {R V : Type*} [CommRing R] [AddCommMonoid V]

theorem collect (n : ℕ) (F : ℕ → ℕ → V) (h : ∀ i j, n < i+j → F i j = 0) :
    (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), F i j) =
      ∑ k ∈ range (n+1), ∑ p ∈ antidiagonal k, F p.1 p.2 := by
  let s := range (n+1) ×ˢ range (n+1)
  have e := sum_fiberwise_eq_sum_filter s (range (n+1))
    (fun p => p.1 + p.2) (fun p => F p.1 p.2)
  rw [sum_filter_of_ne (fun p _ hp => mem_range.mpr
    (by have h' := mt (h p.1 p.2) hp;omega))] at e
  rw [← sum_product _ _ (fun p => F p.1 p.2), ← e]
  apply sum_congr rfl
  intro k hk
  have eq : s.filter (fun p => p.1+p.2 = k) = antidiagonal k := by
    ext p
    simp only [s,mem_filter,mem_product,mem_range,mem_antidiagonal]
    have := mem_range.mp hk
    omega
  rw [eq]

variable [Module R V]

def series (n : ℕ) (s : R) (a : ℕ → V) := ∑ i ∈ range (n+1), s^i • a i

theorem truncate (I : Ideal R) (n : ℕ) (hi : I^(n+1) = ⊥) {s t : R}
    (hs : s ∈ I) (ht : t ∈ I) (i j : ℕ) (h : n < i+j) :
    s^i * t^j = 0 := by
  apply Ideal.mem_bot.mp
  rw [← hi]
  apply Ideal.pow_le_pow_right h
  rw [pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hs i) (Ideal.pow_mem_pow ht j)

theorem binomial (I : Ideal R) (n : ℕ) (hi : I^(n+1) = ⊥) {s t : R}
    (hs : s ∈ I) (ht : t ∈ I) (a : ℕ → V) :
    (∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
      (s^i*t^j) • ((i+j).choose i • a (i+j))) = series n (s+t) a := by
  rw [collect n (fun i j => (s^i*t^j) • ((i+j).choose i • a (i+j)))
    (fun i j h => by simp only [truncate I n hi hs ht i j h,zero_smul]),series]
  apply sum_congr rfl
  intro k _
  rw [(Commute.all s t).add_pow',sum_smul]
  apply sum_congr rfl
  intro p hp
  rw [mem_antidiagonal.mp hp, smul_assoc,smul_comm]

theorem ordered_eval {T : Type*} [Ring T] [Algebra R T] (n : ℕ)
    {s : R} (hs : s^(n+1) = 0) (a b c : ℕ → T)
    (h : ∀ i, (∑ p ∈ antidiagonal i, a p.1 * b p.2) = c i) :
    series n s a * series n s b = series n s c := by
  simp only [series,sum_mul_sum,smul_mul_assoc]
  simp only [mul_smul_comm,smul_smul,← pow_add]
  rw [collect n (fun i j => s^(i+j) • (a i * b j))
    (fun i j h => by simp only [pow_eq_zero_of_le h hs,zero_smul])]
  apply sum_congr rfl
  intro i _
  rw [← h i,smul_sum]
  apply sum_congr rfl
  intro p hp
  rw [mem_antidiagonal.mp hp]

end
end GLCJet.Translation
