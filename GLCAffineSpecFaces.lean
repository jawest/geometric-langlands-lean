import GLCAffineSpecRecognition
import GLCAffineTripleScalar
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-! Actual base changes of an arbitrary affine overlap isomorphism. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open GLCAffineOverlapScheme GLCAffineTripleOverlap GLCAffineTripleScalar
open GLCAffineSpecRecognition

namespace GLCAffineSpecBraid
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 90000
set_option maxRecDepth 600

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C]
local notation "L" => (B ⊗[A] B)
local notation "T" => (L ⊗[A] B)
local notation "Sp[" X "]" => Spec (CommRingCat.of X)
local notation "p" => Spec.map (CommRingCat.ofHom (algebraMap B C))
local notation "s" => second A B
local notation "t" => first A B
local notation "Y[" i "]" => pullback (endpoint A B i) p
local notation "π[" i "]" => pullback.fst (endpoint A B i) p
local notation "x[" i "]" => pullback.snd (endpoint A B i) p
variable (e : OverIso A B C)

section Faces
variable {i j : Slot} (q : Spec (CommRingCat.of ((B ⊗[A] B) ⊗[A] B)) ⟶ Spec (CommRingCat.of (B ⊗[A] B)))
  (hi : q ≫ first A B = endpoint A B i) (hj : q ≫ second A B = endpoint A B j)

/-- Identify the direct endpoint with the iterated pullback. -/
def iterated (a : Sp[L] ⟶ Sp[B]) (ha : q ≫ a = endpoint A B i) :
    Y[i] ≅ pullback q (pullback.fst a p) :=
  pullback.congrHom ha.symm (rfl : p = p) ≪≫ (pullbackRightPullbackFstIso a p q).symm

/-- Pull back the actual isomorphism along q and identify its endpoints. -/
def face : Y[j] ≅ Y[i] :=
  iterated A B C q s hj ≪≫
    asIso (pullback.map q (pullback.fst s p) q (pullback.fst t p)
      (𝟙 _) e.val.hom (𝟙 _) (by simp) (by rw [Category.comp_id, e.property])) ≪≫
    (iterated A B C q t hi).symm

/-- Projection from the second endpoint to the original second pullback. -/
def back : Y[j] ⟶ pullback s p :=
  (iterated A B C q s hj).hom ≫ pullback.snd _ _

theorem back_fst : back A B C q hj ≫ pullback.fst s p = π[j] ≫ q := by
  simp only [back, iterated, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    pullbackRightPullbackFstIso_inv_snd_fst, pullback.congrHom_hom, pullback.map,
    pullback.lift_fst_assoc, Category.id_comp]

theorem back_snd : back A B C q hj ≫ pullback.snd s p = x[j] := by
  simp only [back, iterated, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    pullbackRightPullbackFstIso_inv_snd_snd, pullback.congrHom_hom, pullback.map,
    pullback.lift_snd, Category.comp_id]

theorem face_fst : (face A B C e q hi hj).hom ≫ π[i] = π[j] := by
  simp only [face, iterated, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    Category.assoc, pullback.congrHom_inv, pullback.congrHom_hom, asIso_hom, pullback.map,
    pullback.lift_fst, Category.comp_id, pullbackRightPullbackFstIso_hom_fst,
    pullbackRightPullbackFstIso_inv_fst]

theorem face_snd :
    (face A B C e q hi hj).hom ≫ x[i] = back A B C q hj ≫ e.val.hom ≫ pullback.snd t p := by
  simp only [face, back, iterated, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    Category.assoc, pullback.congrHom_inv, asIso_hom, pullback.map, pullback.lift_snd,
    Category.comp_id, pullbackRightPullbackFstIso_hom_snd, pullback.lift_snd_assoc]
end Faces

def face12 : Y[Slot.second] ≅ Y[Slot.first] :=
  face A B C e (i := .first) (j := .second) (pair₁₂ A B) rfl rfl

def face23 : Y[Slot.third] ≅ Y[Slot.second] :=
  face A B C e (i := .second) (j := .third) (pair₂₃ A B) (pair₂₃_first A B) (pair₂₃_second A B)

def face13 : Y[Slot.third] ≅ Y[Slot.first] :=
  face A B C e (i := .first) (j := .third) (pair₁₃ A B) (pair₁₃_first A B) (pair₁₃_second A B)

/-- The geometric cocycle has the contravariant order 3 → 2 → 1. -/
def Cocycle : Prop := face23 A B C e ≪≫ face12 A B C e = face13 A B C e

end
end GLCAffineSpecBraid
