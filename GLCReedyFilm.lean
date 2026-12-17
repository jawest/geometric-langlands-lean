import GLCReedyTrack
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
open CoherentNerve CochainComplex HomologicalComplex SimplicialModule
open scoped Classical ZeroObject
variable {k : Type u} [Field k] {F : ℕ → Ch k} (f : ∀ i, F i ⟶ F (i+1))
variable {A B C : Ch k} {i j : ℕ}
local notation "Q" => HomotopyCategory.quotient (Mod k) (ComplexShape.up ℤ)
open HomComplex SimplicialCategory MonoidalCategory PathExtension
open Mapping (Space)

variable (A) (x : (mappingModule k B C) _⦋1⦌)

/-- Vary the input map and the interval coordinate simultaneously. -/
def film : Space A B ⊗ Δ[1] ⟶ Space A C :=
  (Space A B ◁ (SSet.yonedaEquiv (X := Space B C)).symm x) ≫
    (mappingSSetEnrichment k).comp A B C

theorem film_end (j : Fin 2) (g : B ⟶ C)
    (h : ((mappingModule k B C).δ (1-j)).hom x = vertex g) :
    endpoint _ j ≫ film A x = underlyingMap ((maps A).map g) := by
  change _ = underlyingMap (FiberCone.push k A g)
  rw [← FiberCone.postcomposition]
  apply NatTrans.ext
  funext t y
  have u : (SSet.stdSimplex.const.{u} 1 j t).down =
      SimplexCategory.const t.unop ⦋0⦌ 0 ≫ SimplexCategory.δ (1-j) := by
    change (_ : t.unop ⟶ ⦋1⦌) = _
    ext l : 3
    fin_cases j <;> rfl
  have e : (Space B C).map (SSet.stdSimplex.const.{u} 1 j t).down.op x =
      (mappingUnitEquiv k B C g).app t PUnit.unit := by
    rw [u,op_comp,FunctorToTypes.map_comp_apply]
    change ((mappingModule k B C).map (SimplexCategory.const t.unop ⦋0⦌ 0).op).hom
      (((mappingModule k B C).δ (1-j)).hom x) = _
    rw [h]
    rfl
  exact congrArg (fun a => ((mappingSSetEnrichment k).comp A B C).app t (y,a)) e

theorem post_apply {n : ℕ} (g : B ⟶ C) (y : (mappingModule k A B) _⦋n⦌) :
    (underlyingMap ((maps A).map g)).app (op ⦋n⦌) y =
      composeSimplex k A B C ((mappingUnitEquiv k B C g).app (op ⦋n⦌) PUnit.unit) y := by
  change (underlyingMap (FiberCone.push k A g)).app (op ⦋n⦌) y = _
  rw [← FiberCone.postcomposition]
  rfl

theorem film_post {U : Ch k} (g : C ⟶ U) :
    film A x ≫ underlyingMap ((maps A).map g) = film A (move g x) := by
  apply NatTrans.ext
  funext t y
  let n := t.unop.len
  let q : (mappingModule k B C) _⦋n⦌ := (Space B C).map y.2.down.op x
  let p := underlyingMap ((maps A).map g)
  let r := underlyingMap ((maps B).map g)
  have e : (Space B U).map y.2.down.op (move g x) = r.app (op ⦋n⦌) q :=
    (congrFun (r.naturality y.2.down.op) x).symm
  change p.app (op ⦋n⦌) (composeSimplex k A B C (n := n) q y.1) =
    composeSimplex k A B U (n := n) ((Space B U).map y.2.down.op (move g x)) y.1
  rw [e]
  unfold p r
  rw [post_apply,post_apply,composeSimplex_assoc]

theorem film_still (g : B ⟶ C) :
    film A (still g) = FieldStages.Weights.Telescope.Ordinal.proj _ ≫
      underlyingMap ((maps A).map g) := by
  change _ = _ ≫ underlyingMap (FiberCone.push k A g)
  rw [← FiberCone.postcomposition]
  apply NatTrans.ext
  funext t y
  have e : (Space B C).map y.2.down.op (still g) = (mappingUnitEquiv k B C g).app t PUnit.unit := by
    change (Space B C).map _ ((Space B C).map (SimplexCategory.σ (0 : Fin 1)).op (vertex g)) = _
    rw [← FunctorToTypes.map_comp_apply,← op_comp]
    rw [show y.2.down ≫ SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const t.unop ⦋0⦌ 0 by
      ext l : 3;exact Subsingleton.elim (α := Fin 1) _ _]
    rfl
  exact congrArg (fun a => ((mappingSSetEnrichment k).comp A B C).app t (y.1,a)) e

end GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
