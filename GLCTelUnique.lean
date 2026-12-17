import GLCTelBuild
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
open Sums
open PathExtension EndpointPath
variable {f : X ⟶ Y}
open scoped ZeroObject

namespace Panel

theorem eq_of_row {b c : (ambient k) _⦋n+1⦌} (x : Cell b X) (y : Cell c X)
    (e : b = c) (h : ∀ (i : V.{u} (n+1)) t (p : (link i).obj t),
      Right.move rfl (congrArg (fun v => atPt v i) e) ((x.read.run i).app t p) =
        (y.read.run i).app t p) : x.val = y.val := by
  subst c
  apply congrArg Cell.val
  apply Cell.injective
  apply Port.ext
  funext i
  apply NatTrans.ext
  funext t p
  exact h i t p

theorem unique (v w : Panel a f) (hc : v.col.read = w.col.read)
    (hf : v.film = w.film) : v = w := by
  apply Panel.ext
  apply eq_of_row v.row w.row (congrArg Cell.val (Cell.injective hc))
  intro i t p
  obtain rfl|⟨i,rfl⟩ := Span.split i
  · exact Cell.unmove rfl v.col.base rfl w.col.base _ _ _ _
      ((v.stem_val p).trans (w.stem_val p).symm)
  exact Cell.unmove rfl (v.col.node i) rfl (w.col.node i) _ _ _ _
    (congrArg (fun z : Film a X => (z.run i).app t p) hf)

variable (w : Panel a f) (θ : ⦋m⦌ ⟶ ⦋n⦌)
def pull : Panel ((ambient k).map θ.op a) f where
  val := (ambient k).map (Span.shift (Span.shift θ)).op w.val
  front := by rw [← FunctorToTypes.map_comp_apply,← op_comp,base_shift,w.front]
  tail := by rw [← FunctorToTypes.map_comp_apply,← op_comp,tail_shift,op_comp,
    FunctorToTypes.map_comp_apply,w.tail]

theorem pull_col : (w.pull θ).col = w.col.pull θ := by
  apply Cell.ext
  change (ambient k).map (SimplexCategory.δ 0).op ((ambient k).map _ _) = _
  rw [← FunctorToTypes.map_comp_apply,← op_comp,Span.Under.drop_shift,op_comp,
    FunctorToTypes.map_comp_apply]
  rfl

theorem pull_diag : (w.pull θ).diag = w.diag.pull θ := by
  apply Cell.ext
  change (ambient k).map (seam _).op ((ambient k).map _ _) = _
  rw [← FunctorToTypes.map_comp_apply,← op_comp,seam_shift,op_comp,
    FunctorToTypes.map_comp_apply]
  rfl

theorem pull_film {v : V.{u} m} (p : (link (bump v)).obj t) :
    ((w.pull θ).film.run v).app t p =
    (w.film.run (act θ v)).app t (Cell.pushed (Span.shift θ) p) := rfl
end Panel

end GLCFoundations.FieldStages.Weights.Telescope
