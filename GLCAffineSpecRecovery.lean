import GLCAmitsurAlgebraCategory
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Affine scheme recovery for a supplied multiplicative coaction

For a flat ring map A → B and a B-algebra C with the coaction laws,
the two maps to Spec B and Spec I exhibit Spec C as their fiber product
over Spec A, where I is the invariant A-subalgebra of C.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open GLCAmitsurAlgebra GLCAmitsurAlgebraCategory

namespace GLCAffineSpecRecovery
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "p" => Spec.map (CommRingCat.ofHom (algebraMap A B))

section Recovery
variable (C : Type u) [CommRing C] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
  (D : Datum A B C) [Module.Flat A B]

local notation "I" => invariants A B C D
local notation "q" => Spec.map (CommRingCat.ofHom (algebraMap A I))
local notation "e" => recover A B C D

/-- Apply Spec to the recovery B-algebra equivalence and then use the
affine pullback associated to the tensor product pushout. -/
def specRecovery : Spec (CommRingCat.of C) ≅ pullback p q :=
  Scheme.Spec.mapIso (e).toRingEquiv.toCommRingCatIso.op ≪≫ (pullbackSpecIso A B I).symm

/-- The cover projection is the given B-algebra structure. -/
theorem specRecovery_fst :
    (specRecovery A B C D).hom ≫ pullback.fst p q =
      Spec.map (CommRingCat.ofHom (algebraMap B C)) := by
  change (Spec.map (CommRingCat.ofHom (e).toRingEquiv.toRingHom) ≫
    (pullbackSpecIso A B I).inv) ≫ pullback.fst _ _ = _
  rw [Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun b => (e).commutes b)

/-- The second projection is induced by the invariant inclusion I → C. -/
theorem specRecovery_snd :
    (specRecovery A B C D).hom ≫ pullback.snd p q =
      Spec.map (CommRingCat.ofHom (I).val.toRingHom) := by
  change (Spec.map (CommRingCat.ofHom (e).toRingEquiv.toRingHom) ≫
    (pullbackSpecIso A B I).inv) ≫ pullback.snd _ _ = _
  rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro i
  change (e) ((1 : B) ⊗ₜ[A] i) = i.val
  rw [recover_tmul, map_one, one_mul]
end Recovery

section Naturality
variable {A B} {X Y : Coact A B}

local notation "base[" Z "]" =>
  Spec.map (CommRingCat.ofHom (algebraMap A (invariants A B (Coact.carrier Z) (Coact.datum Z))))

/-- Base change of the map on invariant spectra along Spec B → Spec A. -/
def pullbackMap (f : X ⟶ Y) : pullback p base[Y] ⟶ pullback p base[X] :=
  pullback.map p base[Y] p base[X] (𝟙 _) (Spec.map (CommRingCat.ofHom (restrict f).toRingHom))
    (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) (by
      rw [Category.comp_id, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      exact RingHom.ext (fun a => ((restrict f).commutes a).symm))

/-- For a coaction-preserving B-algebra map X → Y, both routes start
at Spec Y and end at the recovered fiber product for X. -/
theorem specRecovery_naturality [Module.Flat A B] (f : X ⟶ Y) :
    Spec.map (CommRingCat.ofHom f.hom.toRingHom) ≫
        (specRecovery A B X.carrier X.datum).hom =
      (specRecovery A B Y.carrier Y.datum).hom ≫ pullbackMap f := by
  apply pullback.hom_ext
  · rw [Category.assoc, specRecovery_fst, Category.assoc, pullbackMap, pullback.map,
      pullback.lift_fst, Category.comp_id, specRecovery_fst, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext (fun b => f.hom.commutes b)
  · rw [Category.assoc, specRecovery_snd, Category.assoc, pullbackMap, pullback.map,
      pullback.lift_snd, ← Category.assoc, specRecovery_snd, ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext (fun _ => rfl)
end Naturality

end
end GLCAffineSpecRecovery
