import GLCReturnWindowNet
import GLCSupportDiagonal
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

namespace Branch

inductive Mode | bare | extra
open Mode
abbrev Code (x y : Mode) := {b : Bool // b = true → x = extra ∧ y = extra}

instance category : SmallCategory Mode where
  Hom := Code
  id x := ⟨if x = extra then true else false,fun h => by
    split at h
    · exact ⟨by assumption,by assumption⟩
    contradiction⟩
  comp f g := ⟨f.val && g.val,fun a => by
    obtain ⟨h,l⟩ := Bool.and_eq_true _ _ |>.mp a
    exact ⟨(f.property h).1,(g.property l).2⟩⟩
  id_comp {x _} f := by
    apply Subtype.ext
    change ((if x = extra then true else false) && f.val) = f.val
    by_cases h : f.val = true
    · rw [if_pos (f.property h).1,h];rfl
    simp [Bool.eq_false_iff.mpr h]
  comp_id {_ y} f := by
    apply Subtype.ext
    change (f.val && (if y = extra then true else false)) = f.val
    by_cases h : f.val = true
    · rw [if_pos (f.property h).2,h];rfl
    simp [Bool.eq_false_iff.mpr h]
  assoc f g h := Subtype.ext (Bool.and_assoc f.val g.val h.val)

def drop (x y : Mode) : x ⟶ y := ⟨false,by simp⟩

theorem reset {x y : Mode} (f : x ⟶ y) (z : Mode) :
    f ≫ drop y z = drop x z := Subtype.ext (Bool.and_false _)

instance filtered : IsFiltered Mode where
  nonempty := ⟨bare⟩
  cocone_objs x y := ⟨bare,drop x bare,drop y bare,trivial⟩
  cocone_maps _ y f g := ⟨bare,drop y bare,(reset f bare).trans (reset g bare).symm⟩

abbrev Index := Finset (Set ℕ) × Mode
abbrev labels := CategoryTheory.Prod.fst (Finset (Set ℕ)) Mode

theorem large (c : ℕ → Index) : ¬ ∀ x, ∃ n, Nonempty (x ⟶ c n) := by
  apply mt _ (FieldStages.Weights.FiniteSupport.no_countable_cofinal (fun n => (c n).1))
  intro h s
  obtain ⟨n,⟨f⟩⟩ := h (s,bare)
  exact ⟨n,leOfHom f.1⟩

end Branch

end GLCFoundations.ReturnWindow
