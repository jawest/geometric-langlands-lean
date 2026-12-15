import GLCAffineSpecRecovery
import GLCAffineCechAlgebra
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# Affine recovery respects the geometric Čech transition

The tautological comparison identifies two iterated pullbacks by pasting
and the equality of the two maps from the overlap to the base. For a
supplied multiplicative coaction, the coordinate calculation uses the
invariant inclusion. Flatness is needed only for the recovery isomorphisms.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open GLCAffineOverlapScheme GLCAffineOverlapModule GLCAffineCechAlgebra
open GLCAmitsurAlgebra GLCAffineSpecRecovery

namespace GLCAffineSpecRecoverySquare
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 90000

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "f" => cover A B
local notation "s" => second A B
local notation "t" => first A B

section Pasting
variable {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of A))

/-- The canonical comparison for any scheme over the base. Both iterated
pullbacks reduce to the pullback of q along the common composite. -/
def tautological :
    pullback s (pullback.fst f q) ≅ pullback t (pullback.fst f q) :=
  pullbackRightPullbackFstIso f q s ≪≫
    pullback.congrHom (GLCAffineOverlapScheme.isPullback A B).w.symm (rfl : q = q) ≪≫
    (pullbackRightPullbackFstIso f q t).symm

theorem tautological_fst :
    (tautological A B q).hom ≫ pullback.fst t (pullback.fst f q) =
      pullback.fst s (pullback.fst f q) := by
  simp only [tautological, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    pullbackRightPullbackFstIso_inv_fst, pullback.congrHom_hom, pullback.map,
    pullback.lift_fst, Category.comp_id, pullbackRightPullbackFstIso_hom_fst]

theorem tautological_snd_snd :
    (tautological A B q).hom ≫ pullback.snd t (pullback.fst f q) ≫ pullback.snd f q =
      pullback.snd s (pullback.fst f q) ≫ pullback.snd f q := by
  simp only [tautological, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    pullbackRightPullbackFstIso_inv_snd_snd, pullback.congrHom_hom, pullback.map,
    pullback.lift_snd, Category.comp_id, pullbackRightPullbackFstIso_hom_snd]
end Pasting

variable (C : Type u) [CommRing C] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
  (D : Datum A B C)

local notation "I" => invariants A B C D
local notation "R" => RightRing A B
local notation "p" => Spec.map (CommRingCat.ofHom (algebraMap B C))
local notation "q" => Spec.map (CommRingCat.ofHom (algebraMap A I))
local notation "j" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (Subalgebra.val I)))
local notation "e" => specTransition A B C D

/-- In the tensor model using the second B-action, the coaction followed
by insertion sends an invariant to the right inclusion of its value. -/
theorem insert_invariant (i : I) :
    rightInsert A B C (D.rho i.val) = (1 : R) ⊗ₜ[B] i.val := by
  rw [(mem_invariants A B C D i.val).mp i.property, rightInsert_tmul]
  rfl

/-- The actual transition over the double overlap preserves the map to
the spectrum of the invariant algebra, even before assuming flatness. -/
theorem specTransition_invariants :
    (e).hom ≫ pullback.snd t p ≫ j = pullback.snd s p ≫ j := by
  rw [← Category.assoc, specTransition_snd, Category.assoc]
  refine Eq.trans ?_ (pullbackSpecIso_hom_snd_assoc B R C j)
  apply congrArg (fun g => (pullbackSpecIso B R C).hom ≫ g)
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun i => insert_invariant A B C D i)

variable [Module.Flat A B]
local notation "h" => specRecovery A B C D

section Along
variable (u₀ : Spec (CommRingCat.of (B ⊗[A] B)) ⟶ Spec (CommRingCat.of B))

/-- Pull the recovery isomorphism back along an overlap projection. -/
def recoveryAlong : pullback u₀ p ≅ pullback u₀ (pullback.fst f q) :=
  asIso (pullback.map u₀ p u₀ (pullback.fst f q) (𝟙 _) (h).hom (𝟙 _)
    (by rw [Category.comp_id, Category.id_comp])
    (by rw [Category.comp_id]; exact (specRecovery_fst A B C D).symm))

theorem recoveryAlong_fst :
    (recoveryAlong A B C D u₀).hom ≫ pullback.fst u₀ (pullback.fst f q) =
      pullback.fst u₀ p := by
  rw [recoveryAlong, asIso_hom, pullback.map, pullback.lift_fst, Category.comp_id]

theorem recoveryAlong_snd_snd :
    (recoveryAlong A B C D u₀).hom ≫ pullback.snd u₀ (pullback.fst f q) ≫
        pullback.snd f q = pullback.snd u₀ p ≫ j := by
  rw [recoveryAlong, asIso_hom, pullback.map, ← Category.assoc, pullback.lift_snd,
    Category.assoc]
  exact congrArg (fun g => pullback.snd u₀ p ≫ g) (specRecovery_snd A B C D)
end Along

/-- Both routes go from the second pullback of Spec C to the first
pullback of the recovered scheme, in the order required by Spec. -/
theorem recovery_square :
    e ≪≫ recoveryAlong A B C D t = recoveryAlong A B C D s ≪≫ tautological A B q := by
  apply Iso.ext
  apply (cancel_mono (pullbackRightPullbackFstIso f q t).hom).mp
  apply pullback.hom_ext
  · simp only [Iso.trans_hom, Category.assoc, pullbackRightPullbackFstIso_hom_fst,
      tautological_fst, recoveryAlong_fst, specTransition_fst]
  · simp only [Iso.trans_hom, Category.assoc, pullbackRightPullbackFstIso_hom_snd,
      tautological_snd_snd, recoveryAlong_snd_snd, specTransition_invariants]

end
end GLCAffineSpecRecoverySquare
