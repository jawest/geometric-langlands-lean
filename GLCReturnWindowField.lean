import GLCReturnWindowAbsolute
import GLCApexCutField
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 700000
noncomputable section
universe u
namespace GLCFoundations.ReturnWindow
open scoped Classical
open Ladder (ArrowCode tag)
open Ladder.Window (nodes src dst)
open CoherentNerve CoherentNerve.Cocones FilteredField
open CommaFinal (act)
open Cylinder (Witness)
variable {J : Type u} [SmallCategory J] {o : J} {S T : SSet.{u+1}}

open scoped FieldStages.Weights
open FieldStages.Weights
open SimplicialCategory HomologicalComplex
variable {k : Type u} [Field k] [IsFiltered J] {d : shape J ⟶ ambient k}

/-- Edgewise test on the original coherent field diagram. No coherent inverse
choices or final functor are part of the hypothesis. -/
theorem field (h : Extendible (o:=o) (fun _ f => QuasiIso (Wide.along d f))) :
    ∃ x : ConeData d 0, IsColimitVertex d x ∧ ∀ A : Ch k,
      IsColimitVertex _ (Spaces.applyCone (Spaces.toSpaces A) x) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  letI := Spaces.quasicategory.{u}
  have r : Returns d o := by
    intro i f
    obtain ⟨j,g,a⟩ := h i f
    refine ⟨j,g,?_⟩
    dsimp only
    rw [(Wide.arrow_exists d _).choose_spec,ApexCut.inverse_iff,fieldEdge_triangles_iff k]
    exact a
  obtain ⟨x,a,p⟩ := chosen r
  exact ⟨x,a,fun A => p (Spaces.toSpaces A)⟩

omit [IsFiltered J] in
theorem strictEdge (D : J ⥤ Ch k) {i j : J} (f : i ⟶ j) :
    Wide.along (nerveDiagram D) f = (show Wide.stage (nerveDiagram D) i ⟶
      Wide.stage (nerveDiagram D) j from D.map f) := by
  apply edge_injective
  rw [← (Wide.arrow_exists _ f).choose_spec]
  change CoherentNerve.strict (ComposableArrows.mk₁ f ⋙ D) = edge (D.map f)
  apply congrArg (@CoherentNerve.strict (Ch k) _ _ 1)
  refine ComposableArrows.ext₁ rfl rfl ?_
  change D.map f = 𝟙 _ ≫ D.map f ≫ 𝟙 _
  rw [id_comp,comp_id]

theorem ordinary {D : J ⥤ Ch k} (h : Extendible (o:=o) (fun _ f => QuasiIso (D.map f))) :
    ∃ x : ConeData (nerveDiagram D) 0, IsColimitVertex _ x ∧ ∀ A : Ch k,
      IsColimitVertex _ (Spaces.applyCone (Spaces.toSpaces A) x) := by
  apply field (o:=o)
  intro i f
  obtain ⟨j,g,a⟩ := h i f
  exact ⟨j,g,by dsimp only; rw [strictEdge];exact a⟩

end GLCFoundations.ReturnWindow
