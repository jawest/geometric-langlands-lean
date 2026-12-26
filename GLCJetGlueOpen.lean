import GLCJetOverlapRestriction
import GLCJetLocalAugment
import GLCJetMatrixNilpotent

/-! Jet localization for any model of a principal open. -/
namespace GLCJet.Glue
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1600
set_option synthInstance.maxHeartbeats 210000

open LocalChart TensorProduct
open Overlap (pair principal)

variable (k R : Type) [CommRing k] [CommRing R] [Algebra k R] (d : ℕ)

theorem covers {s : Set R} (hs : Ideal.span s = ⊤) :
    Ideal.span (left k R d '' s) = ⊤ ∧ Ideal.span (right k R d '' s) = ⊤ := by
  constructor
  · change Ideal.span ((left k R d).toRingHom '' s) = ⊤
    rw [← Ideal.map_span,hs,Ideal.map_top]
  · change Ideal.span ((right k R d).toRingHom '' s) = ⊤
    rw [← Ideal.map_span,hs,Ideal.map_top]

theorem jet_unit {m : Type} [Fintype m] [DecidableEq m] (T : Matrix m m (Jets k R d))
    (h : (GraphShear.cut k R (Nat.zero_le d)).mapMatrix T = 1) : IsUnit T := by
  let I := KaehlerDifferential.ideal k R
  choose f hf using fun i j => Ideal.Quotient.mk_surjective ((T-1) i j)
  let F : Matrix m m (R ⊗[k] R) := Matrix.of f
  have he : (Ideal.Quotient.mk (I^(d+1))).mapMatrix F = T-1 := Matrix.ext hf
  have hm (i j : m) : F i j ∈ I := by
    have a := congrArg (GraphShear.cut k R (Nat.zero_le d)).mapMatrix he
    rw [map_sub,h,map_one,sub_self] at a
    have hz : Ideal.Quotient.mk (I^(0+1)) (F i j) = 0 := congrArg (fun M => M i j) a
    simpa using Ideal.Quotient.eq_zero_iff_mem.mp hz
  have ht := OrdinaryTransport.jet_matrix_one_add_isUnit I F hm d
  rwa [he,add_comm _ (T-1),sub_add_cancel T] at ht

variable {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

def along (f : A →ₐ[k] B) : Jets k A d →+* Jets k B d :=
  letI := f.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq (fun x => (f.commutes x).symm)
  pair k A B d

theorem along_left (f : A →ₐ[k] B) (a : A) : along k d f (left k A d a) = left k B d (f a) := by
  letI := f.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq (fun x => (f.commutes x).symm)
  exact Overlap.left k A B d a

theorem along_right (f : A →ₐ[k] B) (a : A) : along k d f (right k A d a) = right k B d (f a) := by
  letI := f.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq (fun x => (f.commutes x).symm)
  exact Overlap.right k A B d a

theorem back (e : A ≃ₐ[k] B) :
    (along k d e.symm.toAlgHom).comp (along k d e.toAlgHom) = RingHom.id _ := by
  apply jet_hom_ext k A d
  · intro a; simp only [RingHom.comp_apply,along_left,AlgEquiv.coe_algHom,
      AlgEquiv.symm_apply_apply,RingHom.id_apply]
  · intro a; simp only [RingHom.comp_apply,along_right,AlgEquiv.coe_algHom,
      AlgEquiv.symm_apply_apply,RingHom.id_apply]

def liftEquiv (e : A ≃ₐ[k] B) : Jets k A d ≃+* Jets k B d :=
  RingEquiv.ofRingHom (along k d e.toAlgHom) (along k d e.symm.toAlgHom) (back k d e.symm) (back k d e)

variable (A) [Algebra R A] [IsScalarTower k R A]
theorem local_pair (a : R) [IsLocalization.Away a A] :
    letI := (pair k R A d).toAlgebra
    IsLocalization.Away (left k R d a) (Jets k A d) := by
  letI := (pair k R A d).toAlgebra
  let e := IsLocalization.algEquiv (.powers a) (Localization.Away a) A
  let b := e.restrictScalars k
  let t := (localizationEquiv k R d a).trans (liftEquiv k d b)
  have h : t.toRingHom.comp (onSource k R d a).toRingHom = pair k R A d := by
    change (along k d b.toAlgHom).comp ((localizationEquiv k R d a).toRingHom.comp
      (onSource k R d a).toRingHom) = _
    rw [← principal]
    apply jet_hom_ext k R d
    · intro x
      rw [RingHom.comp_apply,Overlap.left,along_left,Overlap.left]
      exact congrArg (left k A d) (e.commutes x)
    · intro x
      rw [RingHom.comp_apply,Overlap.right,along_right,Overlap.right]
      exact congrArg (right k A d) (e.commutes x)
  exact IsLocalization.isLocalization_of_algEquiv (.powers (left k R d a))
    (show LeftLoc k R d a ≃ₐ[Jets k R d] Jets k A d from
      { t with commutes' := fun r => DFunLike.congr_fun h r })

end
end GLCJet.Glue
