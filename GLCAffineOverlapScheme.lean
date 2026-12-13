import GLCAmitsurOverlapRing
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Algebra.Category.Ring.Constructions

/-!
# The affine overlap is a scheme pullback

The two inclusions used by the tensor model are the actual two scheme
projections after applying Spec. Multiplication is the diagonal and the
tensor swap exchanges these projections. On the module side the action
restrictions agree with the two scalar actions already used in the
transition. This does not yet compare pullback sheaves.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open Algebra.TensorProduct (includeLeftRingHom includeRight)
set_option warningAsError true

namespace GLCAffineOverlapScheme

universe u w
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "C" => (B ⊗[A] B)

/-- The map from the affine cover to the base. -/
noncomputable def cover : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

/-- First projection, induced by b ↦ b ⊗ 1. -/
noncomputable def first : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of B) :=
  Spec.map (CommRingCat.ofHom (includeLeftRingHom : B →+* C))

/-- Second projection, induced by b ↦ 1 ⊗ b. -/
noncomputable def second : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of B) :=
  Spec.map (CommRingCat.ofHom (includeRight : B →ₐ[A] C).toRingHom)

/-- The actual scheme pullback square, not merely its underlying topological square. -/
theorem isPullback : IsPullback (first A B) (second A B) (cover A B) (cover A B) :=
  isPullback_Spec_map_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A B B)

/-- The fiber product of affine schemes identified with the overlap. -/
noncomputable def overlapIso :
    pullback (cover A B) (cover A B) ≅ Spec (CommRingCat.of C) :=
  pullbackSpecIso A B B

theorem overlapIso_inv_fst :
    (overlapIso A B).inv ≫ pullback.fst _ _ = first A B :=
  pullbackSpecIso_inv_fst A B B

theorem overlapIso_inv_snd :
    (overlapIso A B).inv ≫ pullback.snd _ _ = second A B :=
  pullbackSpecIso_inv_snd A B B

/-- The ring-factor swap induces the exchange of the two scheme projections. -/
noncomputable def swap : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of C) :=
  Spec.map (CommRingCat.ofHom (GLCAmitsurOverlapRing.swapRing A B).toRingEquiv.toRingHom)

theorem swap_first : swap A B ≫ first A B = second A B := by
  unfold swap first second
  rw [← Spec.map_comp]
  congr 1

theorem swap_second : swap A B ≫ second A B = first A B := by
  unfold swap first second
  rw [← Spec.map_comp]
  congr 1

/-- Multiplication induces the diagonal into the scheme overlap. -/
noncomputable def diagonal : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of C) :=
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lmul' A : C →ₐ[A] B).toRingHom)

theorem diagonal_compare :
    pullback.diagonal (cover A B) = diagonal A B ≫ (overlapIso A B).inv :=
  diagonal_Spec_map A B

variable (P : Type w) [AddCommGroup P] [Module A P] [Module B P] [IsScalarTower A B P]

/-- Restriction along the first projection's ring map is the outer scalar action. -/
theorem action_first (b : B) (x : B ⊗[A] P) :
    GLCAmitsurOverlapRing.action A B P (includeLeftRingHom b) x = b • x := by
  change GLCAmitsurOverlapRing.action A B P (b ⊗ₜ[A] (1 : B)) x = _
  rw [GLCAmitsurOverlapRing.action_tmul, GLCAmitsurOverlap.rightScalar_one]

/-- Restriction along the second projection's ring map is the module-factor action. -/
theorem action_second (b : B) (x : B ⊗[A] P) :
    GLCAmitsurOverlapRing.action A B P ((includeRight : B →ₐ[A] C) b) x =
      GLCAmitsurOverlap.rightScalar A B P b x := by
  change GLCAmitsurOverlapRing.action A B P ((1 : B) ⊗ₜ[A] b) x = _
  rw [GLCAmitsurOverlapRing.action_tmul, one_smul]

end GLCAffineOverlapScheme
