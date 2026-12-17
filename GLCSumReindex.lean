import GLCSumCombine
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sums
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
variable {J : Type u} (F : J → Ch k)

namespace Cell
variable (x : Cell a X) (θ : ⦋m⦌ ⟶ ⦋n⦌)

def pull : Cell ((ambient k).map θ.op a) X where
  val := (ambient k).map (Span.shift θ).op x.val
  base := x.base
  tail := by
    change (ambient k).map (SimplexCategory.δ 0).op _ = _
    rw [← FunctorToTypes.map_comp_apply,← op_comp,Span.Under.drop_shift,
      op_comp,FunctorToTypes.map_comp_apply]
    exact congrArg ((ambient k).map θ.op) x.tail

abbrev pushed {v : V.{u} m} (p : (link v).obj t) : (link (act θ v)).obj t :=
  (((SimplicialThickening.functor (act (Span.shift θ))).map (pt (first _)) (pt (bump v))).app t p)

theorem pull_read {v : V.{u} m} (p : (link v).obj t) :
    ((x.pull θ).read.run v).app t p =
      (x.read.run (act θ v)).app t (pushed θ p) := rfl

theorem via_pull (f : Y ⟶ X) : (via f x).pull θ = via f (x.pull θ) := by
  apply injective
  apply Port.ext
  funext i
  apply NatTrans.ext
  funext t p
  rw [pull_read,via_read,via_read,pull_read]
  rfl
end Cell

theorem tail_index (n : ℕ) : back 0 n = SimplexCategory.δ 0 := by
  ext i : 3
  exact Fin.ext (Nat.add_comm 1 i.val)

theorem source_of (x : (ambient k) _⦋n+1⦌) :
    (ambient k).map (front 0 n).op x = point X ↔ x.obj (pt (first _)) = X := by
  exact simplicialNerveVertices.injective.eq_iff.symm.trans
    (by rw [point,Equiv.apply_symm_apply]; rfl)

end GLCFoundations.FieldStages.Weights.Sums
