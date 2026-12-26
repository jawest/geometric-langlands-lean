import GLCProjectiveLineGluing
import GLCJetOpenTest

/-! The full two-chart cotangent scheme and its morphism to the cone. -/
namespace GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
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
local notation "L" => Localization.Away (x k)
local notation "P" => Polynomial k
open GLC1.ProjectiveLine.TwoChart

def atlas : Scheme.GlueData.{u} := datum (basicIn (x k)) (specEquiv (Moment.overlap k))
def space : Scheme.{u} := (atlas k).glued
def leg (b : Bool) : sp T ⟶ space k :=
  (atlas k).ι (if b then Side.infinity else Side.zero)

instance leg_open (b : Bool) : IsOpenImmersion (leg k b) := (atlas k).ι_isOpenImmersion _

omit [CharZero k] in
theorem covers (z : space k) : ∃ b, z ∈ Set.range (leg k b).base := by
  obtain ⟨i,w,rfl⟩ := (atlas k).ι_jointly_surjective z
  cases i
  · exact ⟨false,w,rfl⟩
  · exact ⟨true,w,rfl⟩

def otherEdge : sp L ⟶ sp T := Spec.map (CommRingCat.ofHom (change k))

omit [CharZero k] in
theorem square : IsPullback (basicIn (x k)) (otherEdge k) (leg k false) (leg k true) := by
  have ec : (specEquiv (Moment.overlap k)).hom ≫ basicIn (x k) = otherEdge k := by
    change Spec.map (CommRingCat.ofHom (flip k)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap T L)) = _
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
    have h : (flip k).comp (algebraMap T L) = change k := RingHom.ext (flip_on k)
    rw [h]; rfl
  rw [← ec]
  exact GLC1.ProjectiveLine.TwoChart.overlap _ _

omit [CharZero k] in
theorem glued : IsPushout (basicIn (x k)) (otherEdge k) (leg k false) (leg k true) :=
  pair_pushout _ (covers k) (square k)

def localMap (b : Bool) : sp T ⟶ sp S := Spec.map (CommRingCat.ofHom (chart k b).toRingHom)

theorem compatibility :
    basicIn (x k) ≫ localMap k false = otherEdge k ≫ localMap k true := by
  change Spec.map (CommRingCat.ofHom (algebraMap T L)) ≫
      Spec.map (CommRingCat.ofHom (north k).toRingHom) =
    Spec.map (CommRingCat.ofHom (change k)) ≫ Spec.map (CommRingCat.ofHom (south k).toRingHom)
  rw [← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp,glue]

def moment : space k ⟶ sp S :=
  (glued k).desc (localMap k false) (localMap k true) (compatibility k)

theorem on_chart (b : Bool) : leg k b ≫ moment k = localMap k b := by
  cases b
  · exact (glued k).inl_desc _ _ _
  · exact (glued k).inr_desc _ _ _

end
end GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
