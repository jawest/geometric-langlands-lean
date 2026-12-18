import GLCWindowAverage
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
def shrink (n : ℕ) : V.{u} (n+1) →o V.{u} n where
  toFun i := ULift.up ⟨min i.down.val n, by omega⟩
  monotone' := fun x y h => min_le_min_right n (show x.down.val ≤ y.down.val from h)

theorem shrink_old (i : V.{u} n) : shrink n (old i) = i := by
  apply ULift.ext
  apply Fin.ext
  exact min_eq_left (Nat.le_of_lt_succ i.down.isLt)

theorem initial_surj (i j : V.{u} n) (a : (paths (old i) (old j)).obj t) :
    ∃ b : (paths i j).obj t,
      (((SimplicialThickening.functor (act (initial n))).map (pt i) (pt j)).app t b) = a := by
  refine ⟨(push (shrink n) (shrink_old i) (shrink_old j)).app t a, ?_⟩
  apply flags_ext
  intro l
  change old '' _ = _
  rw [push_set, Set.image_image]
  refine (Set.image_congr (g := id) ?_).trans (Set.image_id _)
  intro x hx
  obtain ⟨r,rfl⟩|rfl := casesPt x
  · rw [shrink_old]
    rfl
  exact (old_ne j (le_antisymm (le_end _) ((a.obj l).le_right _ hx))).elim


/-- A family of simplices with fixed initial face and fixed last vertex. -/
structure Batch (I : Type u) (T : Ch k) (n : ℕ) where
  val : I → (ambient k) _⦋n+1⦌
  front : ∀ r s, (ambient k).map (initial n).op (val r) =
      (ambient k).map (initial n).op (val s)
  last : ∀ r, (val r).obj (pt (endPt n)) = T

namespace Batch
variable [Nonempty I] (b : Batch I T n)

abbrev obj (x : V.{u} (n+1)) := (b.val (Classical.arbitrary I)).obj (pt x)

theorem same (x : V.{u} (n+1)) (r : I) : (b.val r).obj (pt x) = b.obj x := by
  obtain ⟨i,rfl⟩|rfl := casesPt x
  · exact congrArg (fun z => z.obj (pt i)) (b.front r (Classical.arbitrary I))
  exact (b.last r).trans (b.last _).symm

variable {i j l : V.{u} (n+1)}
abbrev value (a : (paths i j).obj t) (r : I) :=
  move (b.same i r) (b.same j r) (((b.val r).map (pt i) (pt j)).app t a)

theorem transport {x y : (ambient k) _⦋m⦌} (e : x = y) {i j : V.{u} m}
    (a : (paths i j).obj t) (p : x.obj (pt i) = A) (q : x.obj (pt j) = B)
    (p' : y.obj (pt i) = A) (q' : y.obj (pt j) = B) :
    move p q ((x.map (pt i) (pt j)).app t a) = move p' q' ((y.map (pt i) (pt j)).app t a) := by
  subst y; rfl

theorem fixed (a : (paths i j).obj t) (h : j ≠ endPt n) (r s : I) :
    b.value a r = b.value a s := by
  obtain ⟨j,rfl⟩ := (casesPt j).resolve_right h
  obtain ⟨i,rfl⟩|rfl := casesPt i
  · obtain ⟨v,rfl⟩ := initial_surj _ _ a
    exact transport (b.front r s) v (b.same _ r) (b.same _ r) (b.same _ s) (b.same _ s)
  exact (h (le_antisymm (le_end _) (SimplicialThickening.Path.le (a.obj 0)))).elim

theorem law (a : (paths i j).obj t) (v : (paths j l).obj t) (r : I) :
    b.value (Right.join a v) r = comp (b.value a r) (b.value v r) := by
  have e := congrFun (NatTrans.congr_app ((b.val r).map_comp (pt i) (pt j) (pt l)) t) (a,v)
  exact (congrArg (move (b.same i r) (b.same l r)) e).trans
    (move_comp _ (b.same j r) _ _ _)

end Batch

end GLCFoundations.FilteredField.Windows
