import GLCAffineSpecRecognition
import GLCAffineTripleScalar

/-! Tensor coordinates on the two pullbacks and on a triple with a marked endpoint. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open GLCAffineOverlapScheme GLCAffineTripleOverlap GLCAffineTripleScalar
open GLCAffineOverlapModule GLCAffineCechAlgebra GLCAffineCechAlgebraConverse
open GLCAffineSpecRecognition
open Algebra.TensorProduct (includeLeftRingHom includeRight)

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
local notation "R" => RightRing A B
local notation "U" => (L ⊗[B] C)
local notation "V" => (R ⊗[B] C)
local notation "Sp[" X "]" => Spec (CommRingCat.of X)
local notation "p" => Spec.map (CommRingCat.ofHom (algebraMap B C))
local notation "s" => second A B
local notation "t" => first A B
local notation "P₁" => pullbackSpecIso B L C
local notation "P₂" => pullbackSpecIso B R C
attribute [local instance] GLCAffineCechAlgebra.overlapAlgebra
variable (e : OverIso A B C)
variable [Algebra A C] [IsScalarTower A B C]
local notation "E" => (B ⊗[A] C)
local notation "W" => (B ⊗[A] E)
local notation "F" => coordinates A B C (toAlgebra A B C e)

def outer : Sp[E] ⟶ Sp[B] := Spec.map (CommRingCat.ofHom (includeLeftRingHom : B →+* E))
def inner : Sp[E] ⟶ Sp[C] :=
  Spec.map (CommRingCat.ofHom (includeRight : C →ₐ[A] E).toRingHom)

theorem pair_pb : IsPullback (outer A B C) (inner A B C) (cover A B) (p ≫ cover A B) := by
  have h : p ≫ cover A B = Spec.map (CommRingCat.ofHom (algebraMap A C)) := by
    rw [cover, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact (IsScalarTower.algebraMap_eq A B C).symm
  rw [h]
  exact isPullback_Spec_map_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A B C)

def headB : Sp[W] ⟶ Sp[B] :=
  Spec.map (CommRingCat.ofHom (includeLeftRingHom : B →+* W))
def rest : Sp[W] ⟶ Sp[E] :=
  Spec.map (CommRingCat.ofHom (includeRight : E →ₐ[A] W).toRingHom)

omit [Algebra B C] [IsScalarTower A B C] in
theorem frame_pb : IsPullback (headB A B C) (rest A B C) (cover A B)
    (outer A B C ≫ cover A B) := by
  have h : outer A B C ≫ cover A B = Spec.map (CommRingCat.ofHom (algebraMap A E)) := by
    rw [outer, cover, ← Spec.map_comp]
    congr 1
  rw [h]
  exact isPullback_Spec_map_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A B E)

/-- Coordinates (free B slot, C) on the first and second pullbacks. -/
def fromFirst : pullback t p ⟶ Sp[E] :=
  (P₁).hom ≫ Spec.map (CommRingCat.ofHom (leftInsert A B C).toRingHom)
def fromSecond : pullback s p ⟶ Sp[E] :=
  (P₂).hom ≫ Spec.map (CommRingCat.ofHom (rightInsert A B C).toRingHom)

theorem first_outer : fromFirst A B C ≫ outer A B C = pullback.fst t p ≫ s := by
  rw [fromFirst, outer, Category.assoc, ← Spec.map_comp]
  refine Eq.trans ?_ (pullbackSpecIso_hom_fst_assoc B L C s)
  rw [second, ← Spec.map_comp]
  apply congrArg (fun m => (P₁).hom ≫ Spec.map m)
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun b => leftInsert_tmul A B C b 1)

theorem second_outer : fromSecond A B C ≫ outer A B C = pullback.fst s p ≫ t := by
  rw [fromSecond, outer, Category.assoc, ← Spec.map_comp]
  refine Eq.trans ?_ (pullbackSpecIso_hom_fst_assoc B R C t)
  rw [first, ← Spec.map_comp]
  apply congrArg (fun m => (P₂).hom ≫ Spec.map m)
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun b => rightInsert_tmul A B C b 1)

theorem first_inner : fromFirst A B C ≫ inner A B C = pullback.snd t p := by
  rw [fromFirst, inner, Category.assoc, ← Spec.map_comp]
  refine Eq.trans ?_ (pullbackSpecIso_hom_snd B L C)
  apply congrArg (fun m => (P₁).hom ≫ Spec.map m)
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun c => leftInsert_tmul A B C 1 c)

theorem second_inner : fromSecond A B C ≫ inner A B C = pullback.snd s p := by
  rw [fromSecond, inner, Category.assoc, ← Spec.map_comp]
  refine Eq.trans ?_ (pullbackSpecIso_hom_snd B R C)
  apply congrArg (fun m => (P₂).hom ≫ Spec.map m)
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun c => rightInsert_tmul A B C 1 c)

/-- The recognized algebra map computes the given scheme map on these coordinates. -/
theorem change_pair :
    fromSecond A B C ≫ Spec.map (CommRingCat.ofHom (F).toRingHom) =
      e.val.hom ≫ fromFirst A B C := by
  have h : e.val.hom ≫ (P₁).hom = (P₂).hom ≫
      Spec.map (CommRingCat.ofHom (toAlgebra A B C e).toRingEquiv.toRingHom) := by
    rw [toAlgebra_hom, Spec.map_preimage, affine, Iso.trans_hom, Iso.trans_hom,
      Iso.symm_hom, Iso.hom_inv_id_assoc]
  rw [fromSecond, fromFirst, ← Category.assoc e.val.hom, h, Category.assoc, Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg (fun m => (P₂).hom ≫ Spec.map m)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro y
  change rightInsert A B C (F y) = toAlgebra A B C e (leftInsert A B C y)
  exact (rightCoordinates A B C).symm_apply_apply _

/-- Interchange the two free slots. -/
def flipSlots : Sp[W] ⟶ Sp[W] :=
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.leftComm A B B C).toRingEquiv.toRingHom)

/-- Extend the recognized transition over the free outer slot. -/
def act : Sp[W] ⟶ Sp[W] :=
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id A B) F).toRingHom)

omit [Algebra B C] [IsScalarTower A B C] in
theorem flip_head : flipSlots A B C ≫ headB A B C = rest A B C ≫ outer A B C := by
  rw [flipSlots, headB, rest, outer, ← Spec.map_comp, ← Spec.map_comp]
  congr 1

omit [Algebra B C] [IsScalarTower A B C] in
theorem flip_outer : flipSlots A B C ≫ rest A B C ≫ outer A B C = headB A B C := by
  rw [flipSlots, headB, rest, outer, ← Spec.map_comp, ← Spec.map_comp]
  congr 1

omit [Algebra B C] [IsScalarTower A B C] in
theorem flip_inner : flipSlots A B C ≫ rest A B C ≫ inner A B C = rest A B C ≫ inner A B C := by
  rw [flipSlots, rest, inner, ← Spec.map_comp, ← Spec.map_comp]
  congr 1

theorem act_head : act A B C e ≫ headB A B C = headB A B C := by
  rw [act, headB, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro b
  change Algebra.TensorProduct.map (AlgHom.id A B) F (b ⊗ₜ[A] (1 : E)) = b ⊗ₜ[A] (1 : E)
  rw [Algebra.TensorProduct.map_tmul, map_one]
  rfl

theorem act_rest :
    act A B C e ≫ rest A B C = rest A B C ≫ Spec.map (CommRingCat.ofHom (F).toRingHom) := by
  rw [act, rest, ← Spec.map_comp, ← Spec.map_comp]
  congr 1

end
end GLCAffineSpecBraid
