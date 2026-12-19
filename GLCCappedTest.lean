import GLCCappedFiltered
import GLCSpaceBridgeTest

/-! Two different coherent tracks on a filtered grid with no top.
The second test uses parallel arrows and a based loop. -/

open CategoryTheory Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Capped.Grid
open CoherentNerve CoherentNerve.Cocones
open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open FiberCone.Cospan (line)
open Square.Rational (N C side side_faces coefficient coefficient_eq)

abbrev grid := shape (ℕ × ℕ)

local instance arrows : Countable (Ar (ℕ × ℕ)) := by
  letI : Countable (Ar ℕ) := by unfold Ar; infer_instance
  exact countable

def bit {t : SimplexCategoryᵒᵖ} (z : grid.obj t) (f : ℕ × ℕ ⥤ ℕ) : t.unop ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨min (f.obj (z.down.obj i)) 1, by change min _ 1 < 2; omega⟩,
    fun _ _ h => min_le_min (leOfHom (f.map (z.down.map (homOfLE h)))) le_rfl⟩

theorem common : N.δ 1 (side 1) = N.δ 1 (side (-1)) :=
  (side_faces 1).2.2.trans (side_faces _).2.2.symm

def diagram : grid ⟶ ambient ℚ where
  app _ z := KanSquare.run (side 1) (side (-1))
    (bit z (CategoryTheory.Prod.fst _ _)) (bit z (CategoryTheory.Prod.snd _ _))
  naturality _ _ θ := funext fun z => KanSquare.run_naturality _ _ common
    (bit z (CategoryTheory.Prod.fst _ _)) (bit z (CategoryTheory.Prod.snd _ _)) θ.unop

def flag (i j : Fin 2) : grid _⦋2⦌ :=
  ULift.up (show ComposableArrows (ℕ × ℕ) 2 from {
    obj a := (((SimplexCategory.σ i).toOrderHom a).val,((SimplexCategory.σ j).toOrderHom a).val)
    map f := (homOfLE ((SimplexCategory.σ i).toOrderHom.monotone (leOfHom f)),
      homOfLE ((SimplexCategory.σ j).toOrderHom.monotone (leOfHom f)))
    map_id _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    map_comp _ _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) })

theorem cells : diagram.app _ (flag 1 0) = side 1 ∧ diagram.app _ (flag 0 1) = side (-1) := by
  have a (i j : Fin 2) : bit (flag i j) (CategoryTheory.Prod.fst _ _) = SimplexCategory.σ i := by
    ext z : 3;fin_cases i <;> fin_cases z <;> rfl
  have b (i j : Fin 2) : bit (flag i j) (CategoryTheory.Prod.snd _ _) = SimplexCategory.σ j := by
    ext z : 3;fin_cases j <;> fin_cases z <;> rfl
  change KanSquare.run _ _ (bit _ _) (bit _ _) = _ ∧ KanSquare.run _ _ (bit _ _) (bit _ _) = _
  rw [a,b,a,b]
  exact KanSquare.run_triangles _ _ common

abbrev image := diagram ≫ Spaces.toSpaces line

def read (t : ℚ) : (mappingModule ℚ line C) _⦋1⦌ :=
  (Spaces.atId line C).app (op ⦋1⦌)
    (trianglePath ((Spaces.toSpaces line).app _ (side t)))

theorem read_eq (t : ℚ) : read t = Square.Rational.actualPath t :=
  congrFun (NatTrans.congr_app (Spaces.action_atId line C) (op ⦋1⦌)) _

theorem trace (t : ℚ) :
    (let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)
     let y := ((simplexRead ℚ line C 1).hom (read t)).v 0 (-1) (by decide)
     let p := (CochainComplex.mappingCone.fst FiberCone.Cospan.z).1.v (-1) 0 (by decide)
     (e.inv ≫ y ≫ p ≫ e.hom).hom (1 : ℚ)) = t := by
  rw [read_eq]
  exact coefficient_eq t

theorem changed : image.app _ (flag 1 0) ≠ image.app _ (flag 0 1) := by
  intro e
  have r : (Spaces.toSpaces line).app _ (side 1) =
      (Spaces.toSpaces line).app _ (side (-1)) :=
    (congrArg ((Spaces.toSpaces line).app _) cells.1.symm).trans
      (e.trans (congrArg ((Spaces.toSpaces line).app _) cells.2))
  have m : read 1 = read (-1) := by
    have aux {a b : Spaces.nerve.{0} _⦋2⦌} (h : a = b) :
        HEq (trianglePath a) (trianglePath b) := by subst b; rfl
    exact congrArg ((Spaces.atId line C).app _) (eq_of_heq (aux r))
  have q := trace 1
  rw [m,trace] at q
  norm_num at q

theorem regression :
    (∀ i, Spaces.nerve.δ i (image.app _ (flag 1 0)) =
      Spaces.nerve.δ i (image.app _ (flag 0 1))) ∧
    image.app _ (flag 1 0) ≠ image.app _ (flag 0 1) ∧
    ∃ x : ConeData diagram 0, IsColimitVertex diagram x ∧
      IsColimitVertex image (Spaces.applyCone (Spaces.toSpaces line) x) := by
  refine ⟨?_,changed,exists_preserved diagram (FieldStages.Weights.Telescope.Compact.Example.line_good 0)⟩
  intro i
  let p := Spaces.toSpaces line
  have a : N.δ i (side 1) = N.δ i (side (-1)) := by
    fin_cases i
    · exact (side_faces 1).2.1.trans (side_faces _).2.1.symm
    · exact common
    exact (side_faces 1).1.trans (side_faces _).1.symm
  change Spaces.nerve.δ i (p.app _ (diagram.app _ _)) = Spaces.nerve.δ i (p.app _ (diagram.app _ _))
  rw [cells.1,cells.2]
  exact (congrFun (p.naturality (SimplexCategory.δ i).op) _).symm.trans
    ((congrArg (p.app _) a).trans (congrFun (p.naturality (SimplexCategory.δ i).op) _))

end GLCFoundations.FilteredField.Capped.Grid

namespace GLCFoundations.FilteredField.Capped
open CoherentNerve CoherentNerve.Cocones
open scoped FieldStages.Weights
open FieldStages.Weights (Ch)
open SpaceBridge

/-- Discharge the earlier based comparison's remaining Kan-cocone
criterion in the countable case. -/
theorem ordinary_kan {J : Type u} [SmallCategory J] [IsFiltered J] [Countable (Ar J)]
    {k : Type u} [Field k] {A : Ch k} (D : J ⥤ Ch k) (good : PerfectNerve.Good A) :
    IsColimitVertex (SpaceBridge.diagram (D ⋙ representable A)) (coneOf (collected A D)) :=
  (criterion D good).mp (filtered (nerveDiagram D) good (Windows.coherent_colimit D))

namespace Parallel
open FieldStages.Weights.Telescope.Idem (Shape e)
open Test (P)
open SpaceBridge.Example (source good onArrow M toTotal)
open Moore
attribute [local instance] Test.filtered Test.countable

theorem regression :
    IsColimitVertex (SpaceBridge.diagram (P ⋙ representable source)) (coneOf (collected source P)) ∧
    ∃ x : basedEdges M, ¬ Based (onArrow (𝟙 _) x) (onArrow e x) ∧
      onArrow e (onArrow (𝟙 _) x) = onArrow e (onArrow e x) ∧ ¬ Based (toTotal x) 0 := by
  obtain ⟨x,h,j,_,u⟩ := SpaceBridge.Example.regression.2.2.2
  exact ⟨ordinary_kan P good,x,h,j,u⟩

end Parallel
end GLCFoundations.FilteredField.Capped
