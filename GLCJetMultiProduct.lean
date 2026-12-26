import GLCJetMultiMixed

/-! The ordered product of finite duals uses actual 02 pullback and
contraction along 01 and 12. No factorials or characteristic restrictions. -/
namespace GLCJet.MultiParts
open MvPolynomial PolyCoordinates
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 1500
set_option maxRecDepth 2600
attribute [local instance] triple indices

variable (k : Type u) [CommRing k] (σ : Type v)
local notation "A" => P k σ
local notation "J" => LocalChart.Jets k A
local notation "L" => LocalChart.left k A
local notation "R" => LocalChart.right k A
local notation "E" => TripleChart.edgeJet k A

abbrev Dist (n : ℕ) := J n →ₗ[A] A

theorem dist_ext (n : ℕ) (U V : Dist k σ n) (h : ∀ f, U (R n f) = V (R n f)) : U = V := by
  apply LinearMap.ext
  intro z
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective z
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | tmul a b =>
    have hb : LocalChart.q k A n (TensorProduct.tmul k a b) = a • R n b := by
      rw [Algebra.smul_def]
      change _ = L n a * R n b
      rw [LocalChart.left,LocalChart.right,AlgHom.comp_apply,AlgHom.comp_apply,← map_mul]
      change LocalChart.q k A n (TensorProduct.tmul k a b) =
        LocalChart.q k A n (TensorProduct.tmul k a 1 * TensorProduct.tmul k 1 b)
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    change U (LocalChart.q k A n _) = V (LocalChart.q k A n _)
    rw [hb,map_smul,map_smul,h]

variable [DecidableEq σ] [Finite σ]

def term (n : ℕ) (d e : σ →₀ ℕ) (h : d.degree + e.degree ≤ n) (b g : A) :
    Dist k σ n where
  toFun z := b * mixed k σ n d e h (E n 0 1 (R n g) * E n 0 2 z)
  map_add' y z := by rw [map_add,mul_add,map_add,mul_add]
  map_smul' a z := by
    have he : E n 0 2 (L n a) = E n 0 1 (L n a) := by
      rw [TripleChart.edgeJet_left,TripleChart.edgeJet_left]
    have ha : a • z = L n a * z := Algebra.smul_def a z
    rw [ha,map_mul (E n 0 2),he,mul_left_comm (E n 0 1 (R n g)),mixed_scalar,
      RingHom.id_apply,smul_eq_mul,mul_left_comm b]

theorem term_eval (n : ℕ) (d e : σ →₀ ℕ) (h : d.degree + e.degree ≤ n) (b g f : A) :
    term k σ n d e h b g (R n f) =
      b * coeff d (lawRight k σ (g * coeff e (lawRight k σ f))) := by
  have he : E n 0 2 (R n f) = E n 1 2 (R n f) := by
    rw [TripleChart.edgeJet_right,TripleChart.edgeJet_right]
  let a : Index σ n := ⟨d,(Nat.le_add_right _ _).trans h⟩
  let c : Index σ n := ⟨e,(Nat.le_add_left _ _).trans h⟩
  change b * mixed k σ n d e h (E n 0 1 (R n g) * E n 0 2 (R n f)) = _
  rw [he,successive k σ n a c h,← map_mul,read_right,read_right]

theorem evaluate (n : ℕ) (U : Dist k σ n) (f : A) :
    (∑ d : Index σ n, U (word k σ n d.val) * coeff d.val (lawRight k σ f)) = U (R n f) := by
  conv_rhs => rw [← expand k σ n (R n f),map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [map_smul,smul_eq_mul,read_right,mul_comm]

def compose (m n : ℕ) (U : Dist k σ m) (V : Dist k σ n) : Dist k σ (m+n) :=
  ∑ d : Index σ m, ∑ e : Index σ n,
    term k σ (m+n) d.val e.val (Nat.add_le_add d.property e.property)
      (U (word k σ m d.val)) (V (word k σ n e.val))

theorem compose_eval (m n : ℕ) (U : Dist k σ m) (V : Dist k σ n) (f : A) :
    compose k σ m n U V (R (m+n) f) = U (R m (V (R n f))) := by
  rw [compose,LinearMap.sum_apply,← evaluate k σ m U]
  apply Finset.sum_congr rfl
  intro d _
  rw [LinearMap.sum_apply,← evaluate k σ n V f,map_sum,coeff_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [term_eval]

theorem weighted (m n : ℕ) (d : Index σ m) (e : Index σ n) (b g : A) :
    compose k σ m n (b • (basis k σ m).dualBasis d) (g • (basis k σ n).dualBasis e) =
      term k σ (m+n) d.val e.val (Nat.add_le_add d.property e.property) b g := by
  apply dist_ext
  intro f
  rw [compose_eval,term_eval,LinearMap.smul_apply,LinearMap.smul_apply,dual_apply,dual_apply,
    read_right,read_right,smul_eq_mul,smul_eq_mul]

end
end GLCJet.MultiParts
