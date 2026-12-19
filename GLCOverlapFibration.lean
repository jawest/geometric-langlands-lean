import GLCOverlapSlice
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Overlap
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (reverse clock)
open CoherentNerve.Right (tip extend arr)
open Lifting (BeforeLast Horn Kept)
open Cylinder (route route_start route_end)
local notation "𝕀" => EndpointPath.I
variable {X Y S K L P : SSet.{u}} {n : ℕ} {t s : SimplexCategoryᵒᵖ}

variable {y : X _⦋0⦌} {i : Fin (n+2)} (w : Horn (Tail y) i) (z : X _⦋n+1⦌)

def extra : ∀ j : Fin (n+3), j ≠ i.castSucc → X _⦋n+1⦌ :=
  Fin.lastCases (fun _ => z)
    (fun j h => (w.face ⟨j,fun e => h (congrArg Fin.castSucc e)⟩).val)

theorem old (j : Fin (n+2)) (h) :
    extra w z j.castSucc h = (w.face ⟨j,fun e => h (congrArg Fin.castSucc e)⟩).val := by
  simp [extra]

theorem top (h) : extra w z (Fin.last _) h = z := by simp [extra]

/-- Appending the common last vertex turns even the final horn
into a non-final horn. Its extra face is the prescribed source. -/
def append (h : (w.map (start y)).Matches z) : Span.Under.Fan X i.castSucc where
  face := extra w z
  overlap a b e ha hb := by
    induction b using Fin.lastCases with
    | last =>
      change X.δ a (extra w z (Fin.last _) hb) = _
      rw [top,old,last]
      exact h ⟨a,fun r => ha (congrArg Fin.castSucc r)⟩
    | cast b =>
      obtain ⟨a,rfl⟩ := Fin.eq_castSucc_of_ne_last (e.trans_lt (Fin.castSucc_lt_last b)).ne
      have l : a.castSucc ≠ i := fun h => ha (congrArg Fin.castSucc h)
      have r : b.succ ≠ i := fun h => hb (congrArg Fin.castSucc h)
      cases n with
      | zero => fin_cases a; fin_cases b; fin_cases i <;> contradiction
      | succ n =>
        have q := w.compat ⟨b.succ,r⟩ ⟨a.castSucc,l⟩ (SimplexCategory.δ a) (SimplexCategory.δ b)
          (SimplexCategory.δ_comp_δ (show a ≤ b from e))
        change X.δ a.castSucc (extra w z b.succ.castSucc hb) = _
        rw [old,old,face,face]
        exact congrArg Subtype.val q

theorem joint_horn {p : X ⟶ Y} (hp : BeforeLast p) (b : (base p y : SSet) _⦋n+1⦌)
    (h : (w.map (joint p y)).Matches b) :
    ∃ a, w.Matches a ∧ (joint p y).app _ a = b := by
  have m : (w.map (start y)).Matches b.val.1 :=
    fun j => congrArg (fun a : (base p y : SSet) _⦋n⦌ => a.val.1) (h j)
  have r : ((append w b.val.1 m).map p).Matches b.val.2.val := by
    intro j hj
    change Y.δ j b.val.2.val = p.app _ (extra w b.val.1 j hj)
    induction j using Fin.lastCases with
    | last => rw [top,last]; exact Eq.symm b.property
    | cast j =>
      rw [old,face]
      exact congrArg (fun a : (base p y : SSet) _⦋n⦌ => a.val.2.val)
        (h ⟨j,fun e => hj (congrArg Fin.castSucc e)⟩)
  obtain ⟨a,ha,v⟩ := Assembly.relative_fan hp (Fin.castSucc_lt_last i) _ _ r
  have e (j : Kept i) : X.δ j.val.castSucc a = (w.face j).val :=
    (ha _ (fun g => j.property (Fin.castSucc_injective _ g))).trans (old w b.val.1 _ _)
  have f : X.map (tip _).op a = y := by
    obtain ⟨j⟩ : Nonempty (Kept i) := by
      by_cases l : (0 : Fin (n+2)) = i
      · exact ⟨Fin.last (n+1),fun g => Fin.last_pos.ne (l.trans g.symm)⟩
      exact ⟨0,l⟩
    have q : tip n ≫ SimplexCategory.δ j.val.castSucc = tip (n+1) := by
      rw [← Lifting.extend_face]
      ext t : 3; exact Right.extend_tip _
    rw [← q,op_comp,FunctorToTypes.map_comp_apply]
    exact (congrArg (X.map (tip n).op) (e j)).trans (w.face j).property
  let u : (Tail y) _⦋n+1⦌ := ⟨a,f⟩
  refine ⟨u,fun j => Subtype.ext ((face u _).symm.trans (e j)),?_⟩
  exact Subtype.ext (Prod.ext ((last u).symm.trans
    ((ha (Fin.last _) (Fin.castSucc_lt_last i).ne').trans (top _ _ _))) (Subtype.ext v))

theorem joint_left {p : X ⟶ Y} (hp : BeforeLast p) (y : X _⦋0⦌) :
    Cylinder.Left (joint p y) :=
  Assembly.left_of_before (fun _ w b h => joint_horn w hp b h)

end GLCFoundations.FilteredField.Overlap
