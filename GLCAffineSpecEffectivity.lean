import GLCAffineSpecBraid
import GLCAffineSpecRecoverySquare

/-!
# Effectivity for the specified affine scheme pullbacks

Start with an isomorphism from the second pullback of Spec C to the
first over the affine double overlap. Its tensor coordinates determine
an equalizer subalgebra of C. For a flat cover map and the two geometric
laws, pulling back the spectrum of this equalizer recovers Spec C with
the original transition.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open GLCAffineOverlapScheme GLCAffineSpecRecognition GLCAffineSpecBraid
open GLCAffineCechAlgebra GLCAffineCechAlgebraConverse GLCAffineSpecRecovery
open GLCAffineSpecRecoverySquare GLCAmitsurAlgebra

namespace GLCAffineSpecEffectivity
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 500

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C]

local notation "p" => Spec.map (CommRingCat.ofHom (algebraMap B C))
local notation "f" => cover A B
local notation "s" => second A B
local notation "t" => first A B

section Transport
variable {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of A))
  (r : Spec (CommRingCat.of C) ≅ pullback (cover A B) q)
  (hr : r.hom ≫ pullback.fst (cover A B) q = Spec.map (CommRingCat.ofHom (algebraMap B C)))

/-- Pull an arbitrary comparison over Spec B back along one projection. -/
def along (u₀ : Spec (CommRingCat.of (B ⊗[A] B)) ⟶ Spec (CommRingCat.of B)) :
    pullback u₀ p ≅ pullback u₀ (pullback.fst f q) :=
  asIso (pullback.map u₀ p u₀ (pullback.fst f q) (𝟙 _) r.hom (𝟙 _)
    (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, hr]))

/-- Transport the canonical comparison of the two iterated pullbacks
back to the given scheme. Its direction is second to first. -/
def induced : pullback s p ≅ pullback t p :=
  along A B C q r hr s ≪≫ tautological A B q ≪≫ (along A B C q r hr t).symm
end Transport

variable [Algebra A C] [IsScalarTower A B C] (e : OverIso A B C)

local notation "F" => coordinates A B C (toAlgebra A B C e)

/-- The base algebra is specified directly by the overlap isomorphism,
without choosing a coaction. -/
def descended : Subalgebra A C :=
  AlgHom.equalizer ((F).comp Algebra.TensorProduct.includeRight)
    Algebra.TensorProduct.includeRight

theorem mem_descended (c : C) :
    c ∈ descended A B C e ↔ F ((1 : B) ⊗ₜ[A] c) = (1 : B) ⊗ₜ[A] c := Iff.rfl

/-- Any coaction realizing the supplied transition has this equalizer. -/
theorem descended_eq (d : Datum A B C) (hd : specTransition A B C d = e.val) :
    descended A B C e = invariants A B C d := by
  have he : e = ⟨specTransition A B C d, specTransition_fst A B C d⟩ :=
    Subtype.ext hd.symm
  apply SetLike.ext
  intro c
  rw [mem_descended, mem_invariants, he, toAlgebra_specTransition]
  change (coordinates A B C (transition A B C d)).toLinearMap ((1 : B) ⊗ₜ[A] c) = _ ↔ _
  rw [coordinates_transition, GLCAmitsurOverlap.transition_unit]
  rfl

variable [Module.Flat A B]

/-- For coaction recovery, the induced transition is the original
contravariant scheme transition over the double overlap. -/
theorem induced_recovery (d : Datum A B C) :
    induced A B C (Spec.map (CommRingCat.ofHom (algebraMap A (invariants A B C d))))
        (specRecovery A B C d) (specRecovery_fst A B C d) = specTransition A B C d := by
  change recoveryAlong A B C d s ≪≫
    tautological A B (Spec.map (CommRingCat.ofHom (algebraMap A (invariants A B C d)))) ≪≫
      (recoveryAlong A B C d t).symm = _
  rw [← Iso.trans_assoc, ← recovery_square, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

local notation "I" => descended A B C e
local notation "q₀" => Spec.map (CommRingCat.ofHom (algebraMap A I))

/-- The two geometric laws suffice under flatness. The first projection
is induced by B → C, the second by I ↪ C, and transport along the
resulting isomorphism returns exactly the supplied scheme isomorphism. -/
theorem effective
    (hd : sectionSecond A B C ≫ e.val.hom = sectionFirst A B C)
    (hc : Cocycle A B C e) :
    ∃ (r : Spec (CommRingCat.of C) ≅ pullback f q₀)
      (hr : r.hom ≫ pullback.fst f q₀ = p),
      r.hom ≫ pullback.snd f q₀ = Spec.map (CommRingCat.ofHom (I).val.toRingHom) ∧
      induced A B C q₀ r hr = e.val := by
  obtain ⟨d, h⟩ := exists_coaction A B C e hd hc
  rw [descended_eq A B C e d h]
  exact ⟨specRecovery A B C d, specRecovery_fst A B C d, specRecovery_snd A B C d,
    (induced_recovery A B C d).trans h⟩

/-- The canonical comparison map is specified by its two projections,
even before assuming the geometric laws or flatness. -/
def comparisonHom : Spec (CommRingCat.of C) ⟶ pullback f q₀ :=
  pullback.lift p (Spec.map (CommRingCat.ofHom (I).val.toRingHom)) (by
    rw [cover, ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact (IsScalarTower.algebraMap_eq A B C).symm)

variable (hd : sectionSecond A B C ≫ e.val.hom = sectionFirst A B C)
  (hc : Cocycle A B C e)

/-- The isomorphism with the pullback of the descended spectrum. -/
def comparisonIso : Spec (CommRingCat.of C) ≅ pullback f q₀ :=
  have hi : IsIso (comparisonHom A B C e) := by
    obtain ⟨r, hr, hs, _⟩ := effective A B C e hd hc
    have eq : comparisonHom A B C e = r.hom := by
      apply pullback.hom_ext
      · rw [comparisonHom, pullback.lift_fst, hr]
      · rw [comparisonHom, pullback.lift_snd, hs]
    rw [eq]
    infer_instance
  asIso (comparisonHom A B C e)

theorem comparisonIso_fst :
    (comparisonIso A B C e hd hc).hom ≫ pullback.fst f q₀ = p :=
  pullback.lift_fst _ _ _

theorem comparisonIso_snd :
    (comparisonIso A B C e hd hc).hom ≫ pullback.snd f q₀ =
      Spec.map (CommRingCat.ofHom (I).val.toRingHom) :=
  pullback.lift_snd _ _ _

/-- The transition induced by this canonical comparison is exactly e. -/
theorem comparisonIso_induced :
    induced A B C q₀ (comparisonIso A B C e hd hc) (comparisonIso_fst A B C e hd hc) =
      e.val := by
  obtain ⟨r, hr, hs, he⟩ := effective A B C e hd hc
  have eq : r = comparisonIso A B C e hd hc := by
    apply Iso.ext
    apply pullback.hom_ext
    · rw [hr, comparisonIso_fst]
    · rw [hs, comparisonIso_snd]
  subst r
  exact he

end
end GLCAffineSpecEffectivity
