import GLCJetClosedPair

namespace GLCJet.LineSlTwo.Gr.Moment.Incidence
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 2200
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Puncture Puncture.Full GLC1.ProjectiveLine
set_option synthInstance.maxHeartbeats 120000
local notation "sp" A:max => Spec (CommRingCat.of A)

theorem affine_diagonal {R S : Type u} [CommRing R] [CommRing S] (r : R →+* S) :
    IsClosedImmersion (pullback.diagonal (Spec.map (CommRingCat.ofHom r))) := by
  letI := r.toAlgebra
  change IsClosedImmersion (pullback.diagonal (Spec.map (CommRingCat.ofHom (algebraMap R S))))
  rw [diagonal_Spec_map,MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion]
  exact .spec_of_surjective _ fun a => ⟨.tmul R 1 a,
    (Algebra.TensorProduct.lmul'_apply_tmul (R := R) (S := S) 1 a).trans (one_mul a)⟩

/-- The relative product over an affine base sits closed in the absolute product.
Use the affine diagonal and the terminal scheme Spec ℤ. -/
theorem relative_closed {A : Type u} [CommRing A] {X Y : Scheme.{u}}
    (f : X ⟶ sp A) (g : Y ⟶ sp A) :
    IsClosedImmersion (prod.lift (pullback.fst f g) (pullback.snd f g)) := by
  let r : ULift.{u} ℤ →+* A := (Int.castRingHom A).comp (ULift.ringEquiv).toRingHom
  let i := Spec.map (CommRingCat.ofHom r)
  have hd : IsClosedImmersion (pullback.diagonal i) := by
    exact affine_diagonal r
  have h : IsPullback prod.fst prod.snd (f ≫ i) (g ≫ i) := by
    rw [specULiftZIsTerminal.hom_ext (f ≫ i) (specULiftZIsTerminal.from X),
      specULiftZIsTerminal.hom_ext (g ≫ i) (specULiftZIsTerminal.from Y)]
    exact IsPullback.of_is_product (limit.isLimit _) specULiftZIsTerminal
  haveI : IsClosedImmersion (pullback.mapDesc f g i) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (pullback_map_diagonal_isPullback f g i) hd
  have e : prod.lift (pullback.fst f g) (pullback.snd f g) =
      pullback.mapDesc f g i ≫ h.isoPullback.inv := by
    apply Limits.prod.hom_ext
    · rw [prod.lift_fst,Category.assoc,h.isoPullback_inv_fst,
        pullback.mapDesc,pullback.map,pullback.lift_fst,Category.comp_id]
    · rw [prod.lift_snd,Category.assoc,h.isoPullback_inv_snd,
        pullback.mapDesc,pullback.map,pullback.lift_snd,Category.comp_id]
  rw [e]
  infer_instance

variable (k : Type u) [Field k] [CharZero k]

theorem closed_product : IsClosedImmersion
    (prod.lift (moment k) (project k ≫ (standardIso k).hom)) := by
  haveI := pair_closed k
  haveI := relative_closed (coneBase k) (Standard.structureMap k)
  have e : prod.lift (moment k) (toLine k) =
      pairMap k ≫ prod.lift (pullback.fst _ _) (pullback.snd _ _) := by
    apply Limits.prod.hom_ext
    · rw [prod.lift_fst,Category.assoc,prod.lift_fst,pair_fst]
    · rw [prod.lift_snd,Category.assoc,prod.lift_snd,pair_snd]
  change IsClosedImmersion (prod.lift (moment k) (toLine k))
  rw [e]
  infer_instance

end
end GLCJet.LineSlTwo.Gr.Moment.Incidence
