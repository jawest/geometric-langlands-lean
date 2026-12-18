import GLCWindowBatch
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Windows
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open FieldStages.Weights.Discard (comp constAt)
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Filter

namespace Batch
variable [SemilatticeSup I] [Nonempty I] (b : Batch I T n)
variable {i j l : V.{u} (n+1)}

def maps (i j : V.{u} (n+1)) : paths i j ⟶ sHom (b.obj i) (b.obj j) where
  app _ a := collect (b.value a)
  naturality := by
    intro s t f
    funext a
    refine Eq.trans ?_ (collect_nat (b.value a) f)
    apply congrArg collect
    funext r
    exact (congrArg (move (b.same i r) (b.same j r))
      (congrFun (((b.val r).map (pt i) (pt j)).naturality f) a)).trans
      (move_map _ _ _ f)

theorem identity (i : V.{u} (n+1)) :
    eId SSet (pt i) ≫ b.maps i i = eId SSet (b.obj i) := by
  apply NatTrans.ext
  funext t a
  change collect (b.value (unit (pt i) t)) = unit _ t
  refine Eq.trans ?_ (collect_const (I := I) _)
  apply congrArg collect
  funext r
  exact (congrArg (move (b.same i r) (b.same i r))
    (congrFun (NatTrans.congr_app ((b.val r).map_id (pt i)) t) PUnit.unit)).trans
      (move_unit (b.same i r))

theorem pair (a : (paths i j).obj t) (v : (paths j l).obj t) (hj : j < l) :
    collect (b.value (Right.join a v)) = comp (collect (b.value a)) (collect (b.value v)) := by
  have e : b.value a = fun _ => b.value a (Classical.arbitrary I) := funext fun r =>
    b.fixed a (ne_of_lt (lt_of_lt_of_le hj (le_end _))) r _
  rw [funext (b.law a v),e,collect_const,collect_comp]

/-- Averaging the actual enriched path flags gives an enriched functor.
In a strict triple the first interval lies entirely in the fixed face. -/
def simplex : (ambient k) _⦋n+1⦌ where
  obj := b.obj
  map := b.maps
  map_id := b.identity
  map_comp x y z := by
    apply NatTrans.ext
    funext t a
    refine comp_of_strict (J := V.{u} (n+1)) _ b.maps b.identity x y z t a.1 a.2 ?_
    exact fun _ h => b.pair a.1 a.2 h

end Batch

end GLCFoundations.FilteredField.Windows
