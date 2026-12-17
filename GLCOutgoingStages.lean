import GLCOutgoingLimit

/-! # The outgoing comparison for all finite stages and its naturality -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v w
namespace GLCFoundations.FieldStages
open scoped Classical
open HomologicalComplex
variable {k : Type u} [Field k]
local notation "M" => Mod k
variable (T : CochainComplex (ModuleCat.{u} k) ℤ)
open Simplicial Opposite CochainComplex.HomComplex TruncatedHom ConnectiveFiber
namespace Outgoing
variable {A B : CochainComplex (ModuleCat.{u} k) ℤ}
variable (X : CochainComplex (ModuleCat.{u} k) ℤ)
open MappingFiber FiberCone

theorem interchange (f : T ⟶ B) {D : CochainComplex (ModuleCat.{u} k) ℤ} (g : A ⟶ D) :
    push k D f ≫ restrict k B g = restrict k T g ≫ push k A f := by
  rw [← Mapping.maps_push,← Mapping.maps_push,← Mapping.act_app,← Mapping.act_app]
  exact (Mapping.act g).naturality f

def post (f : T ⟶ B) : maps T ⟶ maps B where
  app W := push k W.unop f
  naturality := by
    intro V W g
    change (maps T).map g.unop.op ≫ _ = _ ≫ (maps B).map g.unop.op
    rw [maps_restrict,maps_restrict]
    exact (interchange T f g.unop).symm

abbrev tower := (stages X).op ⋙ maps T

def stageIso : mappingModule k (model X) T ≅ limit (tower T X) := by
  change ((maps T).mapCone (splitCocone X).op).pt ≅ _
  exact (moduleLimit T (c := splitCocone X) (strictColimit X)).conePointUniqueUpToIso
    (limit.isLimit (tower T X))

theorem stage_π (s : Finset (vectors X)) :
    (stageIso T X).hom ≫ limit.π (tower T X) (op s) = restrict k T (Mapping.inc X s) := by
  rw [← maps_restrict]
  exact limit.lift_π ((maps T).mapCone (splitCocone X).op) (op s)

theorem stage_natural (f : T ⟶ B) :
    push k (model X) f ≫ (stageIso B X).hom =
      (stageIso T X).hom ≫ limMap (whiskerLeft (stages X).op (post T f)) := by
  apply limit.hom_ext
  rintro ⟨s⟩
  rw [assoc,assoc,limMap_π,stage_π,← assoc,stage_π]
  exact interchange T f (Mapping.inc X s)

theorem stage_glue (n : ℕ) (z : ∀ s, simplex T ((stages X).obj s) n)
    (e : ∀ s t (f : s ⟶ t), (res T ((stages X).map f) n).hom (z t) = z s) :
    ∃! x : simplex T (model X) n, ∀ s, (res T (Mapping.inc X s) n).hom x = z s :=
  by
    change ∃! x : simplex T (splitCocone X).pt n,
      ∀ s, (res T ((splitCocone X).ι.app s) n).hom x = z s
    exact simplex_glue T (c := splitCocone X) (strictColimit X) n z e

end Outgoing
end GLCFoundations.FieldStages
