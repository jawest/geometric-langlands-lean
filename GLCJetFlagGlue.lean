import GLCJetFlagCross
import GLCJetFlagTest
import GLCJetProjPoint

namespace GLCJet.LineSlTwo.Gr.Moment.Incidence
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 2200
variable (k : Type u) [Field k] [CharZero k]
local notation "R" => MvPolynomial (Fin 3) k
local notation "S" => (R ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
local notation "L" => Localization.Away (x k)
variable (b : Bool)
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Puncture Puncture.Full
set_option synthInstance.maxHeartbeats 120000
local notation "sp" A:max => Spec (CommRingCat.of A)
local notation "P" => Polynomial k

def affine : sp T ≅ sp (Coord k b) := specEquiv (paramIso k b)
def joint : sp L ≅ sp (Patch k false) := specEquiv (localIso k false)
def leftEdge : sp (Patch k false) ⟶ sp (Coord k false) :=
  Spec.map (CommRingCat.ofHom (incl k false))
def rightEdge : sp (Patch k false) ⟶ sp (Coord k true) :=
  Spec.map (CommRingCat.ofHom ((cross k).toRingHom.comp (incl k true)))

theorem left_square :
    basicIn (x k) ≫ (affine k false).hom = (joint k).hom ≫ leftEdge k := by
  change Spec.map (CommRingCat.ofHom (algebraMap T L)) ≫
      Spec.map (CommRingCat.ofHom (toChart k false)) =
    Spec.map (CommRingCat.ofHom (localIso k false).toRingHom) ≫ _
  rw [leftEdge,← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp]
  have h : (localIso k false).toRingHom.comp (incl k false) =
      (algebraMap T L).comp (toChart k false) := RingHom.ext (local_on k false)
  rw [h]

theorem right_square :
    otherEdge k ≫ (affine k true).hom = (joint k).hom ≫ rightEdge k := by
  change Spec.map (CommRingCat.ofHom (change k)) ≫ Spec.map (CommRingCat.ofHom (toChart k true)) =
    Spec.map (CommRingCat.ofHom (localIso k false).toRingHom) ≫ _
  rw [rightEdge,← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp]
  have h : (localIso k false).toRingHom.comp ((cross k).toRingHom.comp (incl k true)) =
      (change k).comp (toChart k true) := RingHom.ext (cross_on k)
  rw [h]

def insertChart : sp (Coord k b) ⟶ space k := (affine k b).inv ≫ leg k b

instance insert_open : IsOpenImmersion (insertChart k b) := by
  unfold insertChart; infer_instance

theorem insert_square :
    leg k b ≫ (Iso.refl (space k)).hom = (affine k b).hom ≫ insertChart k b := by
  rw [insertChart,Iso.hom_inv_id_assoc,Iso.refl_hom,Category.comp_id]

theorem intersection : IsPullback (leftEdge k) (rightEdge k)
    (insertChart k false) (insertChart k true) :=
  (Full.square k).of_iso (joint k) (affine k false) (affine k true) (Iso.refl _)
    (left_square k) (right_square k) (insert_square k false) (insert_square k true)

/-- The old total scheme is a pushout of the two affine incidence schemes. -/
theorem assembly : IsPushout (leftEdge k) (rightEdge k)
    (insertChart k false) (insertChart k true) :=
  (glued k).of_iso (joint k) (affine k false) (affine k true) (Iso.refl _)
    (left_square k) (right_square k) (insert_square k false) (insert_square k true)

theorem map_cone : insertChart k b ≫ moment k = Spec.map (CommRingCat.ofHom (cone k b)) := by
  rw [insertChart,Category.assoc,on_chart]
  change Spec.map (CommRingCat.ofHom (fromChart k b)) ≫ localMap k b = _
  rw [localMap,← Spec.map_comp,← CommRingCat.ofHom_comp,from_cone]

def direction : P →+* Coord k b := (fromChart k b).comp Polynomial.C

omit [CharZero k] in
theorem direction_X : direction k b Polynomial.X = slope k b := from_x k b

omit [CharZero k] in
theorem direction_C (a : k) :
    direction k b (Polynomial.C a) = cone k b (algebraMap k S a) := from_c k b a

theorem map_line : insertChart k b ≫ project k ≫ (standardIso k).hom =
    Spec.map (CommRingCat.ofHom (direction k b)) ≫ projLeg k b := by
  rw [insertChart,Category.assoc,← Category.assoc (leg k b),project_chart,Category.assoc,
    axis_standard,← Category.assoc,direction,CommRingCat.ofHom_comp,Spec.map_comp]
  rfl

end
end GLCJet.LineSlTwo.Gr.Moment.Incidence
