import GLCChainRectStep
import GLCChainRectGrid
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ChainRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open FieldStages.Weights.Telescope.Ordinal
open FieldStages.Weights.Telescope (naturals)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}} {A B U : Finset ℕ} {p j q w : ℕ}

variable {m : ℕ}
local notation "N" => LinearPost.nerve k

/-- The initial edge and the triangle it spans with the tip. -/
def lead (n : ℕ) : ⦋1⦌ ⟶ ⦋n+1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨i.val, by
    change i.val < n+2
    have h : i.val < 2 := i.isLt
    omega⟩,fun _ _ h => h⟩

def ear (n : ℕ) : ⦋2⦌ ⟶ ⦋n+1⦌ :=
  SimplexCategory.Hom.mk (show Fin 3 →o Fin (n+2) from
    ⟨fun i => if i = 0 then 0 else if i = 1 then 1 else Fin.last _,by
      intro i j e
      fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact (absurd e (by decide)) | exact (show (0 : Fin (n+2)) ≤ 1 from Fin.zero_le _) | exact (show (0 : Fin (n+2)) ≤ Fin.last _ from Fin.zero_le _) | exact (show (1 : Fin (n+2)) ≤ Fin.last _ from Fin.le_last _)⟩)

theorem ear_before (h : 0 < n) :
    naturals.map (ear n).op (row n 0).y = (next_slot h).before.y := by
  apply ULift.ext
  refine ComposableArrows.ext (fun i => ?_) (fun _ _ => Subsingleton.elim _ _)
  fin_cases i
  · rfl
  · rfl
  change label 0 (n+1) = 2*(n+1)
  unfold label;split <;> omega

theorem lead_after (h : 0 < n) :
    naturals.map (lead n).op (row n 1).y = naturals.δ 2 (next_slot h).after.y := by
  apply ULift.ext
  refine ComposableArrows.ext (fun i => ?_) (fun _ _ => Subsingleton.elim _ _)
  fin_cases i <;> rfl

theorem mark (h : m < n) {F L : Family N} (f : FaceOn F (row n m).support)
    (a : L.dom (insert (2*m+1) (row n m).support)) (b : ((next_slot h).patch f).Extends L)
    (v : m = 0) :
    (N).map (lead n).op (L.val (row n (m+1)).y (L.down a row_sub)) =
      edge (first ((N).map (ear n).op (F.val (row n m).y ((f _).mpr (Finset.Subset.refl _))))) := by
  subst m
  let d := next_slot h
  have q : (N).map (ear n).op (F.val (row n 0).y ((f _).mpr (Finset.Subset.refl _))) =
      d.input f := (F.nat (ear n).op _ _).symm.trans (F.val_eq _ _ (ear_before h))
  rw [q]
  have gy : (d.patch f).dom d.block.support := Finset.Subset.refl _
  have e : L.val d.block.y (b.1 gy) = DoubleRect.turn (d.input f) :=
    (b.2 _ gy _).trans (d.block.recover _)
  have t := L.nat (SimplexCategory.δ (2 : Fin 4)).op d.block.y (b.1 gy)
  have u := L.nat (SimplexCategory.δ (2 : Fin 3)).op d.after.y
    (L.down (b.1 gy) (monotone_nodes _ (SimplexCategory.δ (2 : Fin 4)).op))
  refine (L.nat (lead n).op _ _).symm.trans ((L.val_eq _ _ (lead_after h)).trans (u.trans ?_))
  refine (congrArg ((N).δ 2) (t.trans ((congrArg ((N).δ 2) e).trans
    (bridge_faces (d.input f)).2.2.1))).trans ?_
  exact (triangle_faces _ _).1

end GLCFoundations.ChainRect
