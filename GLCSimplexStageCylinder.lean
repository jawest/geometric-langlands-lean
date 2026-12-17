import GLCSimplexStageNatural

/-! # A change of source gives a homotopy natural in the target -/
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

abbrev Space (A T : CochainComplex (ModuleCat.{u} k) ℤ) :=
  underlying (mappingModule k A T)


variable (e : (mappingModule k A A) _⦋1⦌)

/-- Whisker an edge of endomorphisms with a variable simplex. -/
def cylinder : Space A X ⊗ I ⟶ Space A X :=
  (show Space A X ⊗ I ⟶ I ⊗ Space A X from
    { app := fun _ x => (x.2, x.1)
      naturality := fun _ _ _ => rfl }) ≫
    ((SSet.yonedaEquiv (X := Space A A)).symm e ▷ Space A X) ≫
      (mappingSSetEnrichment k).comp A A X

theorem cylinder_endpoint (i : Fin 2) (f : A ⟶ A)
    (h : ((mappingModule k A A).δ (1-i)).hom e = (vertexHomEquiv k A A).symm f) :
    endpoint (Space A X) i ≫ cylinder X e = underlyingMap (restrict k X f) := by
  rw [← ConeTrack.precomposition]
  apply NatTrans.ext
  funext j x
  have u : (SSet.stdSimplex.const.{u} 1 i j).down =
      SimplexCategory.const j.unop ⦋0⦌ 0 ≫ SimplexCategory.δ (1-i) := by
    change (_ : j.unop ⟶ ⦋1⦌) = _
    ext l : 3
    fin_cases i <;> rfl
  have r : (Space A A).map (SSet.stdSimplex.const.{u} 1 i j).down.op e =
      (mappingUnitEquiv k A A f).app j PUnit.unit := by
    rw [u,op_comp,FunctorToTypes.map_comp_apply]
    change ((mappingModule k A A).map (SimplexCategory.const j.unop ⦋0⦌ 0).op).hom
      (((mappingModule k A A).δ (1-i)).hom e) = _
    rw [h]
    rfl
  exact congrArg (fun y => ((mappingSSetEnrichment k).comp A A X).app j (y,x)) r

theorem push_apply {n : ℕ} (f : X ⟶ B) (x : (mappingModule k A X) _⦋n⦌) :
    (underlyingMap ((maps A).map f)).app (op ⦋n⦌) x =
      composeSimplex k A X B ((mappingUnitEquiv k X B f).app (op ⦋n⦌) PUnit.unit) x := by
  rw [maps_push,← FiberCone.postcomposition]
  rfl

theorem cylinder_natural (f : X ⟶ B) :
    (underlyingMap ((maps A).map f) ▷ I) ≫ cylinder B e =
      cylinder X e ≫ underlyingMap ((maps A).map f) := by
  apply NatTrans.ext
  funext j x
  let n := j.unop.len
  let q : (mappingModule k A A) _⦋n⦌ := (Space A A).map x.2.down.op e
  let p := underlyingMap ((maps A).map f)
  change composeSimplex k A A B (p.app (op ⦋n⦌) x.1) q =
    p.app (op ⦋n⦌) (composeSimplex k A A X x.1 q)
  unfold p
  rw [push_apply,push_apply,composeSimplex_assoc]

end Mapping
end GLCFoundations.FieldStages
