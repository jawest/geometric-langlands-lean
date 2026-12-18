import GLCUnionFlagBuild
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
theorem injective {z w : (Out b d) _⦋n⦌} (h : display z = display w) : z = w := by
  have ec : cell z = cell w := Cell.injective (Port.ext (congrArg Display.x h))
  apply Subtype.ext
  apply Subtype.ext
  apply data_ext (c := raw z) (e := raw w) (congrArg Cell.val ec)
  intro i t p
  obtain rfl|⟨i,rfl⟩ := Span.split i
  · exact uncast (cell z).base (cell w).base _ _ _ ((head z p).trans (head w p).symm)
  rw [← recover p]
  exact uncast ((cell z).node i) ((cell w).node i) _ _ _
    (congrArg (fun u : Display b d n => (u.sq i).app t ((erase i).app t p,bit p)) h)

variable (z : (Out b d) _⦋n⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌)
theorem x_map {v : V.{u} m} (p : (link v).obj t) :
    ((display ((Out b d).map θ.op z)).x v).app t p =
      ((display z).x (act θ v)).app t (Cell.pushed θ p) := rfl

theorem sq_map {v : V.{u} m} (p : (link v).obj t) (s : I.obj t) :
    ((display ((Out b d).map θ.op z)).sq v).app t (p,s) =
      ((display z).sq (act θ v)).app t (Cell.pushed θ p,s) := by
  change (castTo _ ((cell z).node (act θ v))).app t
    ((row ((raw z).pull (Span.shift θ)) (bump v)).app t (ins p s)) = _
  rw [row_pull,ins_push]
  rfl
end Out

end Resolution
end GLCFoundations.Spaces.Subsets
