import GLCSimplexStageTransport

/-! # Descending the source homotopy through the ordinary filtered colimit -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v w
namespace GLCFoundations.FieldStages
open scoped Classical
open HomologicalComplex
variable {k : Type u} [Field k]
local notation "Ch" => SquareTotal.Ch k
local notation "M" => Mod k
variable (X : CochainComplex (ModuleCat.{u} k) ℤ)
open Simplicial Opposite CochainComplex.HomComplex TruncatedHom ConnectiveFiber
namespace Mapping
variable {A B : CochainComplex (ModuleCat.{u} k) ℤ}
open MonoidalCategory SimplicialModule PathExtension EndpointPath MappingFiber


abbrev erased (A : CochainComplex (ModuleCat.{u} k) ℤ) :=
  (forgetToSSet k).mapCocone (colimit.cocone (stages X ⋙ maps A))

def erasedColimit (A : CochainComplex (ModuleCat.{u} k) ℤ) :
    IsColimit (erased X A) := by
  letI := filtered (vectors X)
  letI : PreservesColimitsOfShape (Finset (vectors X)) (forgetToSSet k) := by
    apply preservesColimitsOfShape_of_evaluation
    intro j
    exact inferInstanceAs (PreservesColimitsOfShape (Finset (vectors X))
      ((evaluation SimplexCategoryᵒᵖ M).obj j ⋙ forget M))
  exact isColimitOfPreserves (forgetToSSet k) (colimit.isColimit _)

variable (e : (mappingModule k A A) _⦋1⦌)

def stagePath : Cocone ((stages X ⋙ maps A) ⋙ forgetToSSet k) where
  pt := path (underlying (total X A))
  ι :=
    { app := fun s => transpose (cylinder ((stages X).obj s) e ≫ underlyingMap (leg X A s))
      naturality := by
        intro s t i
        erw [Category.comp_id]
        apply run_injective
        rw [run_pre,run_transpose,run_transpose]
        change (underlyingMap ((maps A).map ((stages X).map i)) ▷ I) ≫ _ = _
        rw [← assoc,cylinder_natural,assoc]
        have w : (maps A).map ((stages X).map i) ≫ leg X A t = leg X A s :=
          colimit.w (stages X ⋙ maps A) i
        rw [← w]
        rfl }

def totalCylinder : underlying (total X A) ⊗ I ⟶ underlying (total X A) :=
  run ((erasedColimit X A).desc (stagePath X e))

theorem total_endpoint (i : Fin 2) (f : A ⟶ A)
    (h : ((mappingModule k A A).δ (1-i)).hom e = (vertexHomEquiv k A A).symm f) :
    endpoint (underlying (total X A)) i ≫ totalCylinder X e =
      underlyingMap (change X f) := by
  rw [totalCylinder,run_eval]
  apply (erasedColimit X A).hom_ext
  intro s
  rw [← assoc,(erasedColimit X A).fac]
  change transpose (cylinder ((stages X).obj s) e ≫ underlyingMap (leg X A s)) ≫ _ =
    underlyingMap (leg X A s) ≫ _
  rw [← run_eval,run_transpose,← assoc,cylinder_endpoint _ e i f h]
  exact congrArg (fun m => underlyingMap m) (change_leg X f s).symm

theorem totalCylinder_leg (s : Finset (vectors X)) :
    (underlyingMap (leg X A s) ▷ I) ≫ totalCylinder X e =
      cylinder ((stages X).obj s) e ≫ underlyingMap (leg X A s) := by
  rw [totalCylinder,← run_pre]
  change run ((erased X A).ι.app s ≫ _) = _
  rw [(erasedColimit X A).fac]
  exact run_transpose _

theorem cylinder_compare :
    (underlyingMap (compareMap X A) ▷ I) ≫ cylinder (model X) e =
      totalCylinder X e ≫ underlyingMap (compareMap X A) := by
  apply Function.LeftInverse.injective (show Function.LeftInverse
    (run (S := underlying (total X A)) (T := Space A (model X))) transpose from run_transpose)
  apply (erasedColimit X A).hom_ext
  intro s
  apply run_injective
  rw [run_pre,run_pre,run_transpose,run_transpose]
  change (underlyingMap (leg X A s) ▷ I) ≫ _ = (underlyingMap (leg X A s) ▷ I) ≫ _
  rw [← assoc,← assoc, totalCylinder_leg,assoc (cylinder _ e)]
  have w : underlyingMap (leg X A s) ≫ underlyingMap (compareMap X A) =
      underlyingMap ((maps A).map (inc X s)) := congrArg (fun m => underlyingMap m) (compare_leg X s)
  rw [← MonoidalCategory.comp_whiskerRight,w,cylinder_natural]

theorem restrict_id : restrict k X (𝟙 A) = 𝟙 _ := by
  rw [restrict_eq,precompose_id,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
  rfl

theorem change_id : change X (𝟙 A) = 𝟙 _ := by
  apply colimit.hom_ext
  intro s
  change leg X A s ≫ _ = leg X A s ≫ _
  rw [change_leg,restrict_id,id_comp,comp_id]

/-- The canonical comparison for a cohomologically perfect source is
a simplicial homotopy equivalence after forgetting to simplicial sets.
The two homotopies are compatible with the comparison itself. -/
theorem perfect_transport (a : PerfectNerve.Good A) :
    ∃ H : underlying (total X A) ⊗ I ⟶ underlying (total X A),
    ∃ K : Space A (model X) ⊗ I ⟶ Space A (model X),
      endpoint _ 0 ≫ H = 𝟙 _ ∧
      endpoint _ 1 ≫ H = underlyingMap (compareMap X A) ≫ underlyingMap (back X a) ∧
      endpoint _ 0 ≫ K = 𝟙 _ ∧
      endpoint _ 1 ≫ K = underlyingMap (back X a) ≫ underlyingMap (compareMap X A) ∧
      (underlyingMap (compareMap X A) ▷ I) ≫ K = H ≫ underlyingMap (compareMap X A) := by
  letI := mappingSimplicialCategory (A := M) k
  obtain ⟨z,h,g⟩ := (homotopy_iff_mappingEdge k (𝟙 A) (project A)).mp
    ⟨fieldCohomologyModelHomotopy A⟩
  rw [mappingSimplicialCategory_vertex] at h g
  let p : (mappingModule k A A) _⦋1⦌ := z
  refine ⟨totalCylinder X p,cylinder (model X) p,?_,?_,?_,?_,cylinder_compare X p⟩
  · rw [total_endpoint X p 0 (𝟙 A) h,change_id]
    rfl
  · rw [total_endpoint X p 1 (project A) g,← compare_back X a]
    rfl
  · rw [cylinder_endpoint _ p 0 (𝟙 A) h,restrict_id]
    rfl
  · rw [cylinder_endpoint _ p 1 (project A) g,← back_compare X a]
    rfl

end Mapping
end GLCFoundations.FieldStages
