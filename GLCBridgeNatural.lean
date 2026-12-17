import GLCBridgeBuild
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Bridge
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights (relabel)
open CoherentNerve.Span
open FieldStages.Weights.Sums (link casesHead)
open FieldStages.Weights.Telescope (spine generator meeting assemble assemble_gen spine_ext back_one both_left both_right upPath start finish)
open EndpointPath (I)
variable {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Kan.{u}} {i j : V.{u} n} {a : nerve.{u} _⦋n⦌}
variable {F : ℕ → Kan.{u}} {f : ∀ j, F j ⟶ F (j+1)}
variable {b d : Data f 0}

namespace Out
theorem injective {z w : (Out b d) _⦋n⦌} (h : display z = display w) : z = w := by
  have ec : cell z = cell w := Cell.injective (Port.ext (congrArg Display.x h))
  apply Subtype.ext
  apply Subtype.ext
  apply data_ext (b := raw z) (d := raw w) (congrArg Cell.val ec)
  intro l i t p r
  obtain rfl|⟨i,rfl⟩ := Span.split i
  · exact Cell.unmove rfl (cell z).base rfl (cell w).base _ _ _ _
      ((top z l p r).trans (top w l p r).symm)
  rw [← recover p]
  exact Cell.unmove rfl ((cell z).node i) rfl ((cell w).node i) _ _ _ _
    (congrArg (fun u : Display b d n => (u.sq l i).app t (((erase i).app t p,bit p),r)) h)

variable (z : (Out b d) _⦋n⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌)
theorem x_map {v : V.{u} m} (p : (link v).obj t) :
    ((display ((Out b d).map θ.op z)).x v).app t p =
      ((display z).x (act θ v)).app t (Cell.pushed θ p) := rfl

theorem sq_map (l) {v : V.{u} m} (p : (link v).obj t) (s r : I.obj t) :
    ((display ((Out b d).map θ.op z)).sq l v).app t ((p,s),r) =
      ((display z).sq l (act θ v)).app t ((Cell.pushed θ p,s),r) := by
  change Right.move rfl ((cell z).node (act θ v))
    (((view ((raw z).pull (Span.shift θ))).run l (bump v)).app t (ins p s,r)) = _
  rw [view_pull,ins_push]
  rfl
end Out
end GLCFoundations.Spaces.Bridge
