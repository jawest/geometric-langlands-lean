import GLCWeightRetraction

/-! # The actual strict cocone and all its mixed maps -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {k : Type u} [Field k] (T X : Ch k) {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {p q : ℕ}

open AlgebraicTopology AlexanderWhitney

theorem orient_zero (A : SimplicialObject (ModuleCat.{u} k)) :
    (orient A).app (op ⦋0⦌) = 𝟙 (A _⦋0⦌) := by
  have h := congrArg (fun f => f ≫ includeN A 0) (orient_project A 0)
  simp only [Category.assoc,project_includeN,DoldKan.PInfty_f_0,sign,one_smul] at h
  exact h

theorem undo_const {A B : Ch k} (f : A ⟶ B) (t : SimplexCategoryᵒᵖ) :
    ((undo (mappingModule k A B)).app t).hom ((mappingUnitEquiv k A B f).app t PUnit.unit) =
      (mappingUnitEquiv k A B f).app t PUnit.unit := by
  let v := mappingModule k A B
  let w := mappingUnitEquiv k A B f
  let θ := (SimplexCategory.const t.unop ⦋0⦌ 0).op
  have e := FunctorToTypes.naturality _ _ (underlyingMap (undo v)) θ
    (w.app (op ⦋0⦌) PUnit.unit)
  have h : ((undo v).app (op ⦋0⦌)).hom (w.app (op ⦋0⦌) PUnit.unit) =
      w.app (op ⦋0⦌) PUnit.unit := by
    change ((orient (oppositeModule v)).app _).hom _ = _
    rw [orient_zero]; rfl
  have g : (underlying v).map θ (w.app (op ⦋0⦌) PUnit.unit) = w.app t PUnit.unit :=
    (congrFun (w.naturality θ) PUnit.unit).symm
  change ((undo v).app t).hom ((underlying v).map θ _) =
    (underlying v).map (Span.turn (arr θ.unop)).op (((undo v).app (op ⦋0⦌)).hom _) at e
  rw [g,h] at e
  exact e.trans (congrFun (w.naturality (Span.turn (arr θ.unop)).op) PUnit.unit).symm

abbrev ordinary (f : model X ⟶ T) : (BK.whole T X) _⦋0⦌ :=
  (mappingUnitEquiv k (model X) T f).app (op ⦋0⦌) PUnit.unit

def cone (f : model X ⟶ T) : (fiber T X) _⦋0⦌ :=
  fromEnd T X ((BK.forward T X).app (op ⦋0⦌) (ordinary T X f))

abbrev canonical := cone (model X) X (𝟙 (model X))

theorem canonical_image :
    toEnd (model X) X (canonical X) =
      (BK.forward (model X) X).app (op ⦋0⦌) (ordinary (model X) X (𝟙 _)) :=
  to_from _ _ _

theorem on_strict (f : model X ⟶ T) (s : Finset (vectors X))
    (a : (BK.flags s).obj t) (b : (Δ[0] : SSet.{u}).obj t) :
    ((((BK.forward T X).app (op ⦋0⦌) (ordinary T X f)).app (op s)).app t (a,b)) =
      (mappingUnitEquiv k _ T (Mapping.inc X s ≫ f)).app t PUnit.unit := by
  have h : (BK.whole T X).map b.down.op (ordinary T X f) =
      (mappingUnitEquiv k (model X) T f).app t PUnit.unit :=
    (congrFun ((mappingUnitEquiv k (model X) T f).naturality b.down.op) PUnit.unit).symm
  change (underlyingMap ((Outgoing.maps T).map (Mapping.inc X s).op)).app t
    ((BK.whole T X).map b.down.op (ordinary T X f)) = _
  rw [h,Outgoing.maps_restrict,← ConeTrack.precomposition,mappingUnitEquiv_comp]; rfl

theorem cone_paths (f : model X ⟶ T) (d : StringOf X p) {i : V.{u} p} {j : V.{u} 0}
    (a : (cross i j).obj t) :
    Right.move (labelL T X d i) (labelR T X d j)
      ((((cone T X f).val.cells.app (op ⦋p⦌) (ULift.up d)).map
        (pt (L 0 i)) (pt (R p j))).app t a) =
      (mappingUnitEquiv k _ T (Mapping.inc X (atStage X d i) ≫ f)).app t PUnit.unit := by
  let z := (BK.forward T X).app (op ⦋0⦌) (ordinary T X f)
  change Right.move (labelL T X d i) (labelR T X d j)
    ((grid T X z d (L 0 i) (R p j)).app t a) = _
  rw [gridCross,cancel_move,readEnd]
  unfold z
  rw [on_strict,undo_const]

end GLCFoundations.FieldStages.Weights
