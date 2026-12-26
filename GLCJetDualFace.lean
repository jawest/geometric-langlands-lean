import GLCJetDualMixed
namespace GLCJet.PolynomialLine.Action.Dual
open CoefficientJet PolyCoordinates MvPolynomial Finset
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1800
set_option maxRecDepth 3000

local notation "J" => LocalChart.Jets ℚ B
local notation "L" => LocalChart.left ℚ B
open Laws
open scoped TripleCoordinates
attribute [local instance] triple
local notation "E" => TripleChart.edgeJet ℚ B
local notation "P" => LocalChart.right ℚ B

abbrev Dist (n : ℕ) := J n →ₗ[B] B

/-- Contract the long face against two successive basis elements.
The coefficient g of the inner operator lives at the middle endpoint. -/
def term (n : ℕ) (i j : Fin (n+1)) (h : i.val+j.val ≤ n) (b g : B) : Dist n where
  toFun z := b * mixed n i.val j.val h (E n 0 1 (P n g) * E n 0 2 z)
  map_add' y z := by rw [map_add,mul_add,map_add,mul_add]
  map_smul' a z := by
    have he : E n 0 2 (L n a) = E n 0 1 (L n a) := by
      rw [TripleChart.edgeJet_left,TripleChart.edgeJet_left]
    rw [smul_eq,map_mul (E n 0 2),he,mul_left_comm (E n 0 1 (P n g)),mixed_scalar,
      RingHom.id_apply,smul_eq_mul,mul_left_comm b]

theorem term_eval (n : ℕ) (i j : Fin (n+1)) (h : i.val+j.val ≤ n) (b g f : B) :
    term n i j h b g (P n f) =
      b * (Q i.val).val (g * (Q j.val).val f) := by
  have he : E n 0 2 (P n f) = E n 1 2 (P n f) := by
    rw [TripleChart.edgeJet_right,TripleChart.edgeJet_right]
  change b * mixed n i.val j.val h (E n 0 1 (P n g) * E n 0 2 (P n f)) = _
  rw [he,successive,← map_mul,eval_Q f n j,eval_Q _ n i]

/-- Endpoint evaluation detects equality on the full principal-parts dual. -/
theorem dist_ext (n : ℕ) (U V : Dist n) (h : ∀ f, U (P n f) = V (P n f)) : U = V := by
  apply LinearMap.ext
  intro z
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective z
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | tmul a b =>
    have hb : LocalChart.q ℚ B n (TensorProduct.tmul ℚ a b) = a • P n b := by
      rw [smul_eq,LocalChart.left,LocalChart.right,AlgHom.comp_apply,AlgHom.comp_apply,
        ← map_mul]
      change LocalChart.q ℚ B n (TensorProduct.tmul ℚ a b) =
        LocalChart.q ℚ B n (TensorProduct.tmul ℚ a 1 * TensorProduct.tmul ℚ 1 b)
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    change U (LocalChart.q ℚ B n _) = V (LocalChart.q ℚ B n _)
    rw [hb,map_smul,map_smul,h]

theorem evaluate (n : ℕ) (U : Dist n) (f : B) :
    (∑ i : Fin (n+1), U (jump n ^ i.val) * (Q i.val).val f) = U (P n f) := by
  conv_rhs => rw [← expansion n (P n f),map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,eval_Q f n i,mul_comm]

/-- Realization in the concrete finite-order operator algebra. -/
def realize (n : ℕ) (U : Dist n) : Ops :=
  ∑ i : Fin (n+1), mulOperator (U (jump n ^ i.val)) * Q i.val

theorem realize_apply (n : ℕ) (U : Dist n) (f : B) :
    (realize n U).val f = U (P n f) := by
  change Ops.val (realize n U) f = _
  rw [realize,map_sum,LinearMap.sum_apply]
  refine Eq.trans ?_ (evaluate n U f)
  apply sum_congr rfl
  intro i _
  exact eval_mul _ _

theorem realize_injective (n : ℕ) : Function.Injective (realize n) := by
  intro U V h
  apply dist_ext n
  intro f
  rw [← realize_apply,← realize_apply,h]

theorem realize_term (n : ℕ) (i j : Fin (n+1)) (h : i.val+j.val ≤ n) (b g : B) :
    realize n (term n i j h b g) =
      (mulOperator b * Q i.val) * (mulOperator g * Q j.val) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  rw [realize_apply,term_eval]
  change _ = (mulOperator b).val ((Q i.val).val ((mulOperator g).val ((Q j.val).val f)))
  rw [eval_mul,eval_mul]

end
end GLCJet.PolynomialLine.Action.Dual
