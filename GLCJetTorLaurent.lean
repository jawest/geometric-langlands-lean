import GLCJetTorChange
import Mathlib.Algebra.Polynomial.Laurent

/-! The reduced Laurent axis inside the localization used for Tor. -/
namespace GLCJet.Excess
open CategoryTheory TensorProduct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
open DualNumber GLCJet.Incidence GLCJet.LineSlTwo.Gr
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
variable (k : Type u) [Field k] [CharZero k]
local notation "D" => k[ε]
local notation "S" => (MvPolynomial (Fin 3) k ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
attribute [local instance 2000] CommRing.toRing Ring.toSemiring
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512

local notation "L" => Localization.Away (x k)
local notation "j" => algebraMap T L
attribute [local instance] laurentModule pointModule openAction

attribute [local instance] northAction southAction
local notation "P" => Polynomial k
local notation "A" => LaurentPolynomial k
open LaurentPolynomial (invert)

def axisIn : A →+* L :=
  IsLocalization.Away.lift (Polynomial.X : P)
    (g := (j).comp Polynomial.C)
    (isUnit_iff_exists_inv.mpr ⟨y k,xy k⟩)

omit [CharZero k] in
theorem axis_polynomial (p : P) :
    axisIn k p.toLaurent = j (Polynomial.C p) :=
  IsLocalization.Away.lift_eq _ _ _

omit [CharZero k] in
theorem axis_minus : axisIn k (LaurentPolynomial.T (-1)) = y k := by
  have e : axisIn k (LaurentPolynomial.T 1) = j (x k) := by
    rw [← Polynomial.toLaurent_X,axis_polynomial];rfl
  apply (isUnit_iff_exists_inv.mpr ⟨_,xy k⟩).mul_right_inj.mp
  rw [xy,← e,← map_mul,← LaurentPolynomial.T_add,add_neg_cancel,
    LaurentPolynomial.T_zero,map_one]

omit [CharZero k] in
theorem axis_flip (p : P) : axisIn k (invert p.toLaurent) = change k (Polynomial.C p) := by
  have h : (axisIn k).comp ((invert (R := k)).toRingEquiv.toRingHom.comp Polynomial.toLaurent) =
      (change k).comp Polynomial.C := by
    apply Polynomial.ringHom_ext
    · intro a
      change axisIn k (invert (Polynomial.toLaurent (Polynomial.C a))) =
        change k (algebraMap k T a)
      rw [Polynomial.toLaurent_C,LaurentPolynomial.invert_C,← Polynomial.toLaurent_C,
        axis_polynomial,change_c]
      rfl
    · change axisIn k (invert (Polynomial.toLaurent Polynomial.X)) = change k (x k)
      rw [Polynomial.toLaurent_X,LaurentPolynomial.invert_T,axis_minus,change_x]
  exact DFunLike.congr_fun h p

theorem reduced_faithful (p : A) : j (t k) ∣ axisIn k p → p = 0 := by
  intro h
  obtain ⟨n,q,e⟩ := IsLocalization.Away.surj (Polynomial.X : P) p
  have hq : j (t k) ∣ j (Polynomial.C q) := by
    rw [← axis_polynomial]
    change j (t k) ∣ axisIn k (algebraMap P A q)
    rw [← e,map_mul]
    exact dvd_mul_of_dvd_left h _
  have hz : t k ∣ Polynomial.C q :=
    (open_kernel k _).mp ((open_ann k _).mpr hq)
  rw [t,Polynomial.X_dvd_iff,Polynomial.coeff_C_zero] at hz
  rw [hz,map_zero] at e
  have u : IsUnit (algebraMap P A Polynomial.X) :=
    IsLocalization.map_units A (⟨Polynomial.X,Submonoid.mem_powers _⟩ :
      Submonoid.powers (Polynomial.X : P))
  exact (u.pow n).mul_left_inj.mp (by rw [e,zero_mul])

def readOverlap (a b : A) : laurentTor k :=
  northColumns k (axisIn k a,axisIn k b)

theorem readOverlap_eq (a b c d : A) :
    readOverlap k a b = readOverlap k c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have g : northColumns k (axisIn k (a-c),axisIn k (b-d)) = 0 := by
      rw [map_sub,map_sub,northColumns]
      change (_ - _) • _ + (_ - _) • _ = _
      rw [sub_smul,sub_smul,sub_add_sub_comm]
      exact sub_eq_zero.mpr h
    obtain ⟨f,l⟩ := (north_kernel k _ _).mp g
    exact ⟨sub_eq_zero.mp (reduced_faithful k _ f),sub_eq_zero.mp (reduced_faithful k _ l)⟩
  · rintro ⟨rfl,rfl⟩;rfl

end
end GLCJet.Excess

/-! The two chart submodules, and a deliberate change of the southern second frame. -/
namespace GLCJet.Excess
open CategoryTheory TensorProduct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
open DualNumber GLCJet.Incidence GLCJet.LineSlTwo.Gr
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
variable (k : Type u) [Field k] [CharZero k]
local notation "D" => k[ε]
local notation "S" => (MvPolynomial (Fin 3) k ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
attribute [local instance 2000] CommRing.toRing Ring.toSemiring
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512

local notation "L" => Localization.Away (x k)
local notation "j" => algebraMap T L
attribute [local instance] laurentModule pointModule openAction

attribute [local instance] northAction southAction
local notation "P" => Polynomial k
open LaurentPolynomial (invert)

structure PairedLine where
  northM : ModuleCat.{u} P
  southM : ModuleCat.{u} P
  n : P ≃ₗ[P] northM
  s : P ≃ₗ[P] southM

def signedLine : PairedLine k where
  northM := letI : Module P ↥(northSpan k) := axisAction (A := P) (signedClass k)
            ModuleCat.of P ↥(northSpan k)
  southM := letI : Module P ↥(southSpan k) := axisAction (A := P) (reciprocalClass k)
            ModuleCat.of P ↥(southSpan k)
  n := northFrame k
  s := southFrame k

theorem north_extra_inj :
    Function.Injective (fun p : P => Polynomial.C p • northExtra k) := by
  intro a b h
  have e := @north_two k _ _ (0,a) (0,b)
  exact congrArg Prod.snd (e (by
    change Polynomial.C (0 : P) • signedClass k + _ = Polynomial.C (0 : P) • signedClass k + _
    exact congrArg (Polynomial.C (0 : P) • signedClass k + ·) h))

theorem south_extra_inj :
    Function.Injective (fun p : P => Polynomial.C p • southExtra k) := by
  intro a b h
  have e := @south_two k _ _ (0,a) (0,b)
  exact congrArg Prod.snd (e (by
    change Polynomial.C (0 : P) • reciprocalClass k + _ = Polynomial.C (0 : P) • reciprocalClass k + _
    exact congrArg (Polynomial.C (0 : P) • reciprocalClass k + ·) h))

def twiceUnit : Pˣ :=
  Units.map (Polynomial.C : k →+* P).toMonoidHom (Units.mk0 2 (by norm_num))

theorem twice_val : (twiceUnit k).val = 2 := map_ofNat (Polynomial.C : k →+* P) 2

def extraLine : PairedLine k where
  northM := letI := axisAction (A := P) (northExtra k)
            ModuleCat.of P (singleAxis (A := P) (northExtra k))
  southM := letI := axisAction (A := P) (southExtra k)
            ModuleCat.of P (singleAxis (A := P) (southExtra k))
  n := axisEquiv _ (northExtra_kill k) (north_extra_inj k)
  s := (LinearEquiv.smulOfUnit (twiceUnit k)).trans
    (axisEquiv _ (southExtra_kill k) (south_extra_inj k))

def nPair (a b : P) : affineTor k :=
  Polynomial.C a • signedClass k + Polynomial.C b • northExtra k

def sPair (a b : P) : reciprocalTor k :=
  Polynomial.C a • reciprocalClass k + Polynomial.C (2*b) • southExtra k

theorem s_pair_frame (a b : P) :
    (southFrame k a).val +
      (axisEquiv _ (southExtra_kill k) (south_extra_inj k) ((twiceUnit k).val * b)).val =
      sPair k a b := by rw [twice_val]; rfl

section
attribute [local instance] reciprocalModule
theorem south_quad_scale (p : T) :
    southRestrict k (p • southExtra k) = change k p • southQuadratic k := by
  have e : (localizeSouth k).comp (mult (south k).toRingHom p) =
      (times k (change k p)).comp (localizeSouth k) :=
    LinearMap.ext (fun a => map_mul (change k) p a)
  change (move D (mult (south k).toRingHom p) ≫ move D (localizeSouth k)) (southExtra k) = _
  rw [← move_comp,e,move_comp,ModuleCat.comp_apply]
  rfl
end

theorem n_restrict (p q : P) :
    northRestrict k (nPair k p q) = readOverlap k p.toLaurent q.toLaurent := by
  rw [nPair,map_add,north_quad_scale,← north_open_mul,readOverlap,axis_polynomial,axis_polynomial]
  rfl

theorem s_restrict (p q : P) :
    southRestrict k (sPair k p q) =
    readOverlap k (invert p.toLaurent * LaurentPolynomial.T (-1))
      (invert q.toLaurent * LaurentPolynomial.T (-1)) := by
  rw [sPair,map_add,south_quad_scale,← south_open_mul,readOverlap,map_mul (axisIn k),map_mul (axisIn k),
    axis_flip,axis_flip,axis_minus,northColumns]
  change _ = (change k (Polynomial.C p) * y k) • northOnOpen k +
    (change k (Polynomial.C q) * y k) • northQuadratic k
  rw [mul_smul,frame_backward,map_mul,map_ofNat,map_mul,map_ofNat,
    ← quad_forward,← mul_smul]
  have h : change k (Polynomial.C q) * y k * (2 * j (x k)) =
      2 * change k (Polynomial.C q) := by
    calc
      _ = (2 * change k (Polynomial.C q)) * (j (x k) * y k) := by ring
      _ = _ := by rw [xy,mul_one]
  rw [h]

end
end GLCJet.Excess

/-! Reduction modulo the common annihilator realizes the entire generated
overlap submodule as the two Laurent coordinates. -/
namespace GLCJet.Excess
open CategoryTheory TensorProduct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
open DualNumber GLCJet.Incidence GLCJet.LineSlTwo.Gr
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
variable (k : Type u) [Field k] [CharZero k]
local notation "D" => k[ε]
local notation "S" => (MvPolynomial (Fin 3) k ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
attribute [local instance 2000] CommRing.toRing Ring.toSemiring
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512

local notation "L" => Localization.Away (x k)
local notation "j" => algebraMap T L
attribute [local instance] laurentModule pointModule openAction

attribute [local instance] northAction southAction
local notation "P" => Polynomial k
local notation "A" => LaurentPolynomial k
open LaurentPolynomial (invert)

omit [CharZero k] in
theorem reduce_coefficient (b : L) : ∃ p : A, j (t k) ∣ b - axisIn k p := by
  obtain ⟨n,q,e⟩ := IsLocalization.Away.surj (x k) b
  have hb : b = j q * y k ^ n := by
    rw [← e,mul_assoc,← mul_pow,xy,one_pow,mul_one]
  refine ⟨(q.coeff 0).toLaurent * LaurentPolynomial.T (-1) ^ n,?_⟩
  rw [map_mul,axis_polynomial,map_pow,axis_minus,hb,← sub_mul,← map_sub]
  exact dvd_mul_of_dvd_left (map_dvd j (Polynomial.X_dvd_sub_C (p := q))) _

theorem overlap_span (z : laurentTor k) :
    z ∈ Submodule.span L {northOnOpen k,northQuadratic k} ↔
    ∃ a b : A, readOverlap k a b = z := by
  rw [Submodule.span_insert,Submodule.mem_sup]
  constructor
  · rintro ⟨r,hr,s,hs,rfl⟩
    obtain ⟨u,rfl⟩ := Submodule.mem_span_singleton.mp hr
    obtain ⟨v,rfl⟩ := Submodule.mem_span_singleton.mp hs
    obtain ⟨a,ha⟩ := reduce_coefficient k u
    obtain ⟨b,hb⟩ := reduce_coefficient k v
    have h := (north_kernel k _ _).mpr ⟨ha,hb⟩
    change (u - axisIn k a) • northOnOpen k + (v - axisIn k b) • northQuadratic k = 0 at h
    rw [sub_smul,sub_smul,sub_add_sub_comm] at h
    exact ⟨a,b,(sub_eq_zero.mp h).symm⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨_,Submodule.mem_span_singleton.mpr ⟨axisIn k a,rfl⟩,
      _,Submodule.mem_span_singleton.mpr ⟨axisIn k b,rfl⟩,rfl⟩

end
end GLCJet.Excess
