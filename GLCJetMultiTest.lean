import GLCJetMultiBasis

/-! Each coordinate exponent is one. The mixed monomial survives two
separate square-zero cutoffs and dies in total order one. -/
namespace GLCJet.MultiParts
open MvPolynomial
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1600
set_option synthInstance.maxHeartbeats 160000
local notation "S" => Fin 2
local notation "B" => MvPolynomial S ℚ
local notation "D" => MvPolynomial S B

def xy : S →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1

theorem deg_xy : xy.degree = 2 := by rw [xy,Finsupp.degree_add,Finsupp.degree_single,
  Finsupp.degree_single]

def box : Ideal D := Ideal.span (Set.range fun i : S => (X i : D)^2)

theorem box_survives :
    Ideal.Quotient.mk box (monomial xy (-1)) ≠ 0 := by
  intro hz
  have h := Ideal.Quotient.eq_zero_iff_mem.mp hz
  have van (p : D) (hp : p ∈ box) : ∀ q : D, coeff xy (p*q) = 0 := by
    unfold box Ideal.span at hp
    induction hp using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      intro q
      change coeff xy ((X i : D)^2 * q) = 0
      rw [X_pow_eq_monomial,coeff_monomial_mul',if_neg]
      intro hle
      have hu := hle i
      rw [Finsupp.single_eq_same] at hu
      fin_cases i <;> norm_num [xy,Finsupp.single_apply] at hu
    | zero => simp
    | add a b _ _ ha hb => intro q; rw [add_mul,coeff_add,ha,hb,add_zero]
    | smul c a _ ha =>
      intro q
      rw [smul_eq_mul,mul_comm c,mul_assoc,ha]
  have he := van _ h 1
  rw [mul_one,coeff_monomial,if_pos rfl] at he
  exact neg_ne_zero.mpr one_ne_zero he

theorem total_kills : -word ℚ S 1 xy = 0 := by
  rw [above ℚ S 1 xy (by rw [deg_xy]; decide),neg_zero]

theorem signed_pair :
    read ℚ S 2 ⟨xy,deg_xy.le⟩
      ((LocalChart.right ℚ B 2 (X 0) - LocalChart.left ℚ B 2 (X 0)) *
      (LocalChart.left ℚ B 2 (X 1) - LocalChart.right ℚ B 2 (X 1))) = -1 := by
  have h : delta ℚ S 2 0 * delta ℚ S 2 1 = word ℚ S 2 xy := by
    apply (PolyCoordinates.truncatedCoordinateEquiv ℚ S 2).injective
    rw [map_mul,delta_image,delta_image,word_image,← map_mul,xy,MvPolynomial.X,
      MvPolynomial.X,monomial_mul,mul_one]
  rw [← neg_sub (LocalChart.right ℚ B 2 (X 1)),mul_neg,map_neg]
  change -read ℚ S 2 _ (delta ℚ S 2 0 * delta ℚ S 2 1) = _
  rw [h,read_word,if_pos rfl]

end
end GLCJet.MultiParts
