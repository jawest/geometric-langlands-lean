import GLCJetCurlPath
import GLCJetLawCocycle

/-! Each short edge depends only on the first jet. The joint endpoint
depends on the second jet, but its mixed term is symmetric for commuting
directions. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Curl
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 290000
set_option synthInstance.maxSize 2500
set_option synthInstance.maxHeartbeats 220000
open LocalChart ChartComparison Glue Law
attribute [local instance] Glue.pullModule

open TrivSqZeroExt
variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
variable (X Y : Derivation k A A)
local notation "J" => Jets k A 2
local notation "π₁" => GraphShear.cut k A (show 1 ≤ 2 by decide)
local notation "e₀₁" => GraphShear.face k A 0 1
local notation "e₁₂" => GraphShear.face k A 1 2
local notation "e₀₂" => GraphShear.face k A 0 2
local notation "ε" => aug k A 2

def speed : J →+ A :=
  X.liftKaehlerDifferential.toAddMonoidHom.comp
    ((Reverse.coeff k A).comp (π₁).toAddMonoidHom)

theorem speed_pure (a b : A) :
    speed X (left k A 2 a * right k A 2 b) = a * X b := by
  have h : Reverse.coeff k A (right k A 1 b) = D k A b := by
    apply Reverse.inc_inj k A
    rw [Reverse.inc_coeff,aug_right,← Diagonal.right_sub_left]
    rfl
  change X.liftKaehlerDifferential (Reverse.coeff k A (π₁ (left k A 2 a * right k A 2 b))) = _
  rw [map_mul]
  change X.liftKaehlerDifferential (Reverse.coeff k A
    ((left k A 1).toRingHom a * right k A 1 b)) = _
  rw [Reverse.coeff_left,h,map_smul,smul_eq_mul,Derivation.liftKaehlerDifferential_comp_D]

def read : TripleChart.Jets k A 2 →+ A where
  toFun z := (test X Y z).snd.snd
  map_zero' := by simp
  map_add' a b := by simp

theorem first (z : J) :
    (test X Y (e₀₁ z)).fst.fst = ε z ∧
    (test X Y (e₀₁ z)).fst.snd = speed X z ∧
    (test X Y (e₀₁ z)).snd = 0 := by
  obtain ⟨u,hu⟩ := Ideal.Quotient.mkₐ_surjective k (KaehlerDifferential.ideal k A ^ (2+1)) z
  change q k A 2 u = z at hu
  subst z
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [q_tmul,speed_pure,map_mul,face_left,face_right,map_mul,start,middle,
      map_mul,aug_left,aug_right]
    simp [path,step,op_smul_eq_smul]
  | add a b ha hb => simp only [map_add,fst_add,snd_add,ha.1,ha.2.1,ha.2.2,
      hb.1,hb.2.1,hb.2.2,add_zero,and_self]

theorem second (z : J) :
    (test X Y (e₁₂ z)).snd.fst = speed Y z ∧
    (test X Y (e₁₂ z)).snd.snd = X (speed Y z) := by
  obtain ⟨u,hu⟩ := Ideal.Quotient.mkₐ_surjective k (KaehlerDifferential.ideal k A ^ (2+1)) z
  change q k A 2 u = z at hu
  subst z
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [q_tmul,speed_pure,map_mul,face_left,face_right,map_mul,middle,finish]
    simp [path,step,op_smul_eq_smul,Derivation.leibniz,mul_comm]
  | add a b ha hb => simp only [map_add,fst_add,snd_add,ha.1,ha.2,hb.1,hb.2,and_self]

theorem direct (h : Function.Commute X Y) (z : J) :
    read X Y (e₀₂ z) = read Y X (e₀₂ z) := by
  obtain ⟨u,hu⟩ := Ideal.Quotient.mkₐ_surjective k (KaehlerDifferential.ideal k A ^ (2+1)) z
  change q k A 2 u = z at hu
  subst z
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [q_tmul,map_mul,face_left,face_right]
    change (test X Y _).snd.snd = (test Y X _).snd.snd
    rw [map_mul,map_mul,start,start,finish,finish]
    simp [path,step,op_smul_eq_smul,h b]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]

theorem product (a b : J) :
    read X Y (e₀₁ a * e₁₂ b) = ε a * X (speed Y b) + speed X a * speed Y b := by
  change (test X Y _).snd.snd = _
  rw [map_mul,snd_mul,(first X Y a).2.2,op_smul_eq_smul,smul_zero,add_zero,
    smul_eq_mul,snd_mul,op_smul_eq_smul,(first X Y a).1,(first X Y a).2.1,
    (second X Y b).1,(second X Y b).2,smul_eq_mul,smul_eq_mul,mul_comm (speed Y b)]

end
end GLCJet.Curl
