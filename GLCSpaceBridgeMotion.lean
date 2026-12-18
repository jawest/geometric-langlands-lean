import GLCSpaceBridgeLift
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.SpaceBridge
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem
open Spaces (Kan)
variable {J : Type u} [SmallCategory J] {D : J ⥤ Ch k}
variable {K L S : SSet.{u+1}} {r : K ⟶ L} (c : EndCap r) {d : L ⟶ S}
variable (z : ConeData d n)

def motion (b : Time n) (z : ConeData d n) : ConeData (r ≫ d) n :=
  (prepend c z).pull (timed 0 b)

theorem timed_eq (b : Time n) : timed 0 b = back 0 n ≫ slide 0 b := by
  ext i : 3
  exact (slide_back 0 b i).symm

theorem motion_pull (b : Time n) (g : ⦋m⦌ ⟶ ⦋n⦌) :
    (motion c b z).pull g = motion c (g ≫ b) (z.pull g) := by
  have e : g ≫ timed 0 b = timed 0 (g ≫ b) ≫ Span.shift g := by
    rw [timed_eq,timed_eq,← both_zero,← assoc,← back_both,assoc,slide_natural,assoc]
  change (under (r ≫ d)).map g.op ((under (r ≫ d)).map (timed 0 b).op (prepend c z)) =
    (under (r ≫ d)).map (timed 0 (g ≫ b)).op (prepend c (z.pull g))
  rw [parameter]
  change _ = (under (r ≫ d)).map _ ((under (r ≫ d)).map (Span.shift g).op _)
  rw [← FunctorToTypes.map_comp_apply,← FunctorToTypes.map_comp_apply,← op_comp,← op_comp,e]

theorem motion_end : motion c (instant n 1) z = (Cocones.restrict r rfl).app _ z := by
  rw [motion,timed_eq,slide_end,comp_id,drop]

theorem motion_leg (b : Time n) (y : ConeData d 0) :
    motion c b (y.pull (down n)) = (prepend c y).pull b := by
  have h : timed 0 b ≫ Span.shift (down n) = b := by
    rw [← both_zero]
    ext i : 3
    change val (both (𝟙 ⦋0⦌) (down n)) (if val b i = 0 then val (front 0 n) _ else val (back 0 n) i) = _
    split
    · rename_i e
      rw [both_front,e];rfl
    rename_i e
    have u : val b i = 1 := by
      generalize val b i = j at *
      fin_cases j
      · exact (e rfl).elim
      rfl
    rw [both_back,u];rfl
  rw [motion,parameter]
  change (under (r ≫ d)).map (timed 0 b).op ((under (r ≫ d)).map (Span.shift (down n)).op (prepend c y)) = _
  rw [← FunctorToTypes.map_comp_apply,← op_comp,h];rfl

theorem motion_erase (x : ConeData d (n+1)) :
    motion c (clock (instant n 0)) x =
      motion c (clock (instant n 0)) ((x.pull (Right.tip n)).pull (down (n+1))) := by
  have b := Cocones.erase 0 n
  have l : timed 0 (clock (instant n 0)) ≫ Span.shift (down (n+1) ≫ Right.tip n) =
      timed 0 (clock (instant n 0)) := by rw [timed_eq,← both_zero,assoc,b]
  rw [motion,motion,parameter,parameter]
  change _ = (under (r ≫ d)).map (timed 0 (clock (instant n 0))).op ((under (r ≫ d)).map (Span.shift (down (n+1))).op ((under (r ≫ d)).map (Span.shift (Right.tip n)).op (prepend c x)))
  rw [← FunctorToTypes.map_comp_apply (f := (Span.shift (Right.tip n)).op),← op_comp,← Span.shift_comp,
    ← FunctorToTypes.map_comp_apply,← op_comp,l];rfl

end GLCFoundations.FilteredField.SpaceBridge
