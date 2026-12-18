import GLCUnionFlagEntry
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Resolution

variable {J : Type u} {k : Type u} [Field k] {F : J → Ch k} {A : Ch k}
variable {n m : ℕ} {t r : SimplexCategoryᵒᵖ} {i j : V.{u} n}
variable {X : SSet.{u}} {Y Z W : Kan.{u}}
open Bridge (atPt Cell onTail tail_pad bumped peak peak_unit Port frontPt zero drop single)
open CoherentNerve.Span (same_val direct)
variable {b d : Data (stages F A) 0}

open CoherentNerve.Span (stem_unique stem bit)
open FieldStages.Weights.Telescope (start finish)
open Bridge (ins ins_start ins_finish ins_join ins_push erase erase_ins recover bit_ins separate)

namespace Out
variable (z : (Out b d) _⦋n⦌)
abbrev raw : Data (stages F A) (n+1) := z.val.val
theorem front : (raw z).pull (frontPt n) = b := z.val.property
theorem tail : (raw z).pull (drop n) = d.pull (zero n) := z.property
def cell : Cell (peak (apex d) n) (apex b) where
  val := (raw z).tip
  base := congrArg apex (front z)
  tail := by
    have e : d.tip = Right.point (apex d) := simplicialNerveVertices.injective rfl
    exact (congrArg ConeData.tip (tail z)).trans (congrArg (nerve.{u}.map (zero n).op) e)

theorem head (p : (link (first.{u} (n+1))).obj t) :
    (castTo _ (cell z).base).app t ((row (raw z) (first _)).app t p) = track b t := by
  have h := row_eq (front z) (i := first 0) (p := direct t) (cell z).base
  rw [row_pull] at h
  rw [show p = Cell.pushed (v := first 0) (frontPt n) (direct t) from (stem_unique p).trans (stem_unique _).symm]
  exact h

theorem low (p : (link i).obj t) :
    (castTo _ ((cell z).node i)).app t ((row (raw z) (bump i)).app t (start p)) = track d t := by
  have h := row_eq (tail z) (i := i) (p := p) ((cell z).node i)
  rw [row_pull,row_pull,single (Cell.pushed (zero n) p)] at h
  exact h

theorem high (p : (link i).obj t) :
    (castTo _ ((cell z).node i)).app t ((row (raw z) (bump i)).app t (finish p)) =
      (Times _ _ _).app t (track b t,((cell z).read.run i).app t p) := by
  have h : (Bridge.onTail (cell z).val (first _) (bump i)).app t (upPath p) =
      ((cell z).val.map _ _).app t p :=
    same_val (x := first _) (y := bump i) (tail_pad (a := (cell z).val))
      (bumped (cell z).val (first _)) (bumped (cell z).val (bump i)) rfl rfl p
  rw [Telescope.finish,suffix]
  erw [shift_times _ (cell z).base,head]
  exact congrArg (fun v => (Times _ _ _).app t (track b t,
    Right.move (cell z).base ((cell z).node i) v)) h

def display : Display b d n where
  x := (cell z).read.run
  sq i := Bridge.insert i ≫ row (raw z) (bump i) ≫ castTo _ ((cell z).node i)
  low := by
    intro i t p
    change (castTo _ ((cell z).node i)).app t ((row (raw z) (bump i)).app t (ins p _)) = _
    rw [ins_start,low]
  high := by
    intro i t p
    change (castTo _ ((cell z).node i)).app t ((row (raw z) (bump i)).app t (ins p _)) = _
    rw [ins_finish]
    exact high z p
  join := by
    intro i j t p c
    rw [Port.law,peak_unit]
    exact Bridge.right_unit _
  trim := by
    intro i j t p c s
    change (castTo _ ((cell z).node j)).app t ((row (raw z) (bump j)).app t (ins (Right.join p c) s)) = _
    erw [ins_join,suffix,shift_times _ ((cell z).node i)]
    have e := Bridge.lift_tail_all (cell z) c
    rw [peak_unit] at e
    exact (congrArg (fun v => (Times _ _ _).app t
      ((castTo _ ((cell z).node i)).app t ((row (raw z) (bump i)).app t (ins p s)),v)) e).trans
        (right_id _)
end Out

end Resolution
end GLCFoundations.Spaces.Subsets
