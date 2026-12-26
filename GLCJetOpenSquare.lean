import GLCJetOpenCone
import GLCJetOpenPush
import GLCJetPunctureGlue

/-! Transport the cone cover to the two cotangent charts by the localized moment maps. -/
namespace GLCJet.LineSlTwo.Gr.Moment.Puncture
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option maxRecDepth 2400
variable (k : Type u) [Field k] [CharZero k]
local notation "R" => MvPolynomial (Fin 3) k
local notation "S" => (R ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
local notation "A" => Localization.Away (eC k * fC k)
local notation "B" => Localization.Away (x k * t k)
local notation "V" => Localization.Away (t k)
local notation "sp" D:max => Spec (CommRingCat.of D)

def specEquiv {D E : Type u} [CommRing D] [CommRing E] (r : D ≃+* E) :
    sp E ≅ sp D := Scheme.Spec.mapIso r.toCommRingCatIso.op

def chartIso (b : Bool) :
    sp V ≅ sp (Localization.Away (pivot k b)) := specEquiv (openEquiv k b)

def edgeIso : sp B ≅ sp A := specEquiv (doubleEquiv k false)

def cotLeg (b : Bool) : sp V ⟶ coneScheme k := (chartIso k b).hom ≫ coneLeg k b

instance cotLeg_open (b : Bool) : IsOpenImmersion (cotLeg k b) := by
  unfold cotLeg
  infer_instance

def zeroEdge : sp B ⟶ sp V := Spec.map (CommRingCat.ofHom (planeRes k))

def infEdge : sp B ⟶ sp V :=
  Spec.map (CommRingCat.ofHom ((transition k).comp (planeRes k)))

theorem zero_square :
    coneEdge k false ≫ (chartIso k false).inv = (edgeIso k).inv ≫ zeroEdge k := by
  change Spec.map (CommRingCat.ofHom (coneRes k false)) ≫
      Spec.map (CommRingCat.ofHom (backward k false)) =
    Spec.map (CommRingCat.ofHom (invOn k false)) ≫ Spec.map (CommRingCat.ofHom (planeRes k))
  rw [← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp,
    backward_square]

theorem inf_square :
    coneEdge k true ≫ (chartIso k true).inv = (edgeIso k).inv ≫ infEdge k := by
  change Spec.map (CommRingCat.ofHom (coneRes k true)) ≫
      Spec.map (CommRingCat.ofHom (backward k true)) =
    Spec.map (CommRingCat.ofHom (invOn k false)) ≫
      Spec.map (CommRingCat.ofHom ((transition k).comp (planeRes k)))
  rw [← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp,
    ← RingHom.comp_assoc,inverses_agree,backward_square]

theorem cot_square :
    IsPullback (zeroEdge k) (infEdge k) (cotLeg k false) (cotLeg k true) := by
  exact (cone_square k).of_iso (edgeIso k).symm (chartIso k false).symm
    (chartIso k true).symm (Iso.refl _) (zero_square k) (inf_square k)
    (by simp [cotLeg]) (by simp [cotLeg])

theorem cot_covers (z : coneScheme k) : ∃ b, z ∈ Set.range (cotLeg k b).base := by
  obtain ⟨b,y,rfl⟩ := cone_covers k z
  refine ⟨b,(chartIso k b).inv.base y,?_⟩
  have h : (chartIso k b).inv ≫ cotLeg k b = coneLeg k b := by simp [cotLeg]
  exact congrArg (fun u : sp (Localization.Away (pivot k b)) ⟶ coneScheme k => u.base y) h

theorem cot_pushout :
    IsPushout (zeroEdge k) (infEdge k) (cotLeg k false) (cotLeg k true) :=
  pair_pushout (cotLeg k) (cot_covers k) (cot_square k)

end
end GLCJet.LineSlTwo.Gr.Moment.Puncture
