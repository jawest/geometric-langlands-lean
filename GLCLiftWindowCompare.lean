import GLCLiftWindowMotion
import GLCLiftWindowTransfer
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section
universe u
namespace GLCFoundations.LiftWindow
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly FilteredField
open CommaFinal (act)
open ApexNet (start start_zero start_face fill)
open Cylinder (Cell)
variable {P S : SSet.{u+1}} {J : Type u} [PartialOrder J] {t s : SimplexCategoryᵒᵖ} {n m : ℕ}
open MonoidalCategory EndpointPath PathExtension
open Cylinder (Witness)
open scoped FieldStages.Weights
open FieldStages.Weights
open SimplicialCategory HomologicalComplex
variable {k : Type u} [Field k] {A : Ch k}

variable {D E : J ⥤ Ch k} (a : D ⟶ E)

theorem base : row (motion a) 0 = nerveDiagram D := by
  apply NatTrans.ext
  funext t x
  apply congrArg (@CoherentNerve.strict (Ch k) _ _ t.unop.len)
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j f
  rw [eqToHom_refl,eqToHom_refl,id_comp,comp_id]
  exact zero a (x.down.map f)

theorem tip : row (motion a) 1 = nerveDiagram E := by
  apply NatTrans.ext
  funext t x
  apply congrArg (@CoherentNerve.strict (Ch k) _ _ t.unop.len)
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j f
  rw [eqToHom_refl,eqToHom_refl,id_comp,comp_id]
  exact one a (x.down.map f)

theorem axis (i : J) : (motion a).app _ (vertical i 1) = edge (a.app i) := by
  apply congrArg (@CoherentNerve.strict (Ch k) _ _ 1)
  refine ComposableArrows.ext₁ rfl rfl ?_
  rw [eqToHom_refl,eqToHom_refl,id_comp,comp_id]
  exact (cross a (𝟙 i)).trans (by rw [E.map_id,comp_id];rfl)

theorem marked_iff : Marked (motion a) ↔ ∀ i, QuasiIso (a.app i) := by
  unfold Marked
  apply forall_congr'
  intro i
  rw [axis,ApexCut.inverse_iff,fieldEdge_triangles_iff k]

theorem onPoset [IsFiltered J] (h : ∀ i, QuasiIso (a.app i)) :
    Preserved (nerveDiagram D) A ↔ Preserved (nerveDiagram E) A := by
  rw [← base a,← tip a]
  exact along ((marked_iff a).mpr h)

variable {C B : Type u} [SmallCategory C] [SmallCategory B]
  {X Y : C ⥤ Ch k}

theorem reindex (F : B ⥤ C) (X : C ⥤ Ch k) :
    act F ≫ nerveDiagram X = nerveDiagram (F ⋙ X) := rfl

/-- The transformation need only exist after restricting along a final
functor. No strict or natural inverse transformation is required. -/
theorem onWindows [IsFiltered J] (F : J ⥤ C) [F.Final] (v : F ⋙ X ⟶ F ⋙ Y)
    (q : ∀ i, QuasiIso (v.app i)) :
    Preserved (nerveDiagram X) A ↔ Preserved (nerveDiagram Y) A := by
  rw [restrict_iff F,restrict_iff F (nerveDiagram Y),reindex,reindex]
  exact onPoset v q

theorem compare [IsFiltered C] (v : X ⟶ Y) (q : ∀ i, QuasiIso (v.app i)) :
    Preserved (nerveDiagram X) A ↔ Preserved (nerveDiagram Y) A := by
  obtain ⟨o⟩ := (IsFiltered.nonempty : Nonempty C)
  have h : ReturnWindow.Extendible (o:=o) (fun _ _ => True) :=
    fun i _ => ⟨i,𝟙 _,trivial⟩
  exact onWindows (ReturnWindow.net h) (CategoryTheory.whiskerLeft (ReturnWindow.net h) v)
    (fun _ => q _)

theorem mapped_iff [IsFiltered C] (v : X ⟶ Y) (q : ∀ i, QuasiIso (v.app i)) :
    IsColimitVertex _ (Spaces.applyCone (Spaces.toSpaces A) (canonical X)) ↔
      IsColimitVertex _ (Spaces.applyCone (Spaces.toSpaces A) (canonical Y)) := by
  have r (D : C ⥤ Ch k) : Preserved (nerveDiagram D) A ↔
      IsColimitVertex _ (Spaces.applyCone (Spaces.toSpaces A) (canonical D)) :=
    ⟨fun p => anyCone p (Windows.coherent_colimit D),
     fun p => ⟨_,Windows.coherent_colimit D,p⟩⟩
  exact (r X).symm.trans ((compare v q).trans (r Y))

end GLCFoundations.LiftWindow
