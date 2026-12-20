import GLCDirectFinalCover
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 750000
noncomputable section
universe u
namespace GLCFoundations.CommaFinal
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly FilteredField
open CoherentNerve.Span (reverse clock turn)
open EndpointPath (I hold)
open PathExtension (endpoint)
open DirectFinal (Good contracted)
open Windows (Bounds part)
variable {J C D : Type u} [SmallCategory J] [SmallCategory C] [SmallCategory D]
  {S E : SSet.{u+1}} {t : SimplexCategoryᵒᵖ} {n m : ℕ}

def region (w : Bounds J) : (reverse (shape J)).Subcomplex where
  obj := (part w).obj
  map φ _ h := (part w).map (turn (Right.arr φ.unop)).op h

def above (P : J → Prop) : (reverse (shape J)).Subcomplex where
  obj _ z := ∀ i, P (z.down.obj i)
  map φ _ h i := h ((turn (Right.arr φ.unop)).toOrderHom i)

/-- In reversed time replace the terminal segment of a flag by the cone tip. -/
def cut (a : ⦋n⦌ ⟶ ⦋1⦌) : ⦋n⦌ ⟶ ⦋n+1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => if a.toOrderHom i.rev = 0 then Fin.last _ else i.castSucc,by
    intro i j e
    have h := a.toOrderHom.monotone (Fin.rev_le_rev.mpr e)
    dsimp only
    split
    · rename_i b
      rw [if_pos (le_antisymm (h.trans b.le) (Fin.zero_le _))]
    split
    · exact Fin.le_last _
    exact Fin.castSucc_le_castSucc_iff.mpr e⟩

theorem cut_nat (a : ⦋n⦌ ⟶ ⦋1⦌) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    cut (f ≫ a) ≫ Right.extend (turn f) = turn f ≫ cut a := by
  ext i : 3
  change (Right.extend (turn f)).toOrderHom
    (if a.toOrderHom (f.toOrderHom i.rev) = 0 then Fin.last _ else i.castSucc) =
      if a.toOrderHom (f.toOrderHom i.rev).rev.rev = 0 then Fin.last _ else _
  rw [Fin.rev_rev]
  split
  · exact Right.extend_tip _
  exact Right.extend_old _ _

variable {w : Bounds J} (c : Capped.Closed w)
def push : (region w : SSet) ⊗ I ⟶ (region w : SSet) where
  app t z := (part w : SSet).map (cut (n:=t.unop.len) z.2.down).op
    (c.cap.add (n:=t.unop.len) z.1)
  naturality := by
    intro a b φ
    funext z
    let f := Right.arr φ.unop
    let x : (part w : SSet) _⦋a.unop.len⦌ := z.1
    let i : ⦋a.unop.len⦌ ⟶ ⦋1⦌ := z.2.down
    change (part w : SSet).map (cut (f ≫ i)).op
        (c.cap.add ((part w : SSet).map (turn f).op x)) =
      (part w : SSet).map (turn f).op ((part w : SSet).map (cut i).op (c.cap.add x))
    rw [c.cap.pull,← FunctorToTypes.map_comp_apply,← FunctorToTypes.map_comp_apply,
      ← op_comp,← op_comp,cut_nat]

theorem raised (P : J → Prop) (h : P c.tip) : Good (above P) (region w) := by
  apply contracted (push c)
  · intro t x i
    change P ((c.word (n:=t.unop.len) x).node (Fin.last _))
    rw [Patch.last _ (by simp)]
    exact h
  · intro t x
    change (part w : SSet).map (cut (n:=t.unop.len) (SimplexCategory.const _ _ 1)).op
      (c.cap.add (n:=t.unop.len) x) = _
    rw [show cut (n:=t.unop.len) (SimplexCategory.const _ _ 1) = Right.initial _ from by
      ext i : 3;rfl]
    exact c.cap.head _
  intro t x a e i
  change P ((c.word (n:=t.unop.len) x).node
    (if a.down.toOrderHom i.rev = 0 then Fin.last _ else i.castSucc))
  split
  · rw [Patch.last _ (by simp)]
    exact h
  rw [Patch.old _ i.isLt]
  exact e i

end GLCFoundations.CommaFinal
