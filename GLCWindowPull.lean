import GLCWindowSimplex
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

theorem collected_move (e : A = X) (g : B = Y) (f : I → (sHom A B).obj t) :
    move e g (collect f) = collect (fun r => move e g (f r)) := by
  subst X Y
  rfl

theorem collected_eq (e : A = X) (g : B = Y) {f : I → (sHom A B).obj t}
    {v : I → (sHom X Y).obj t} (c : ∀ᶠ r in atTop, move e g (f r) = v r)
    (hf : ¬ flat B → ∀ r s, f r = f s) (hv : ¬ flat Y → ∀ r s, v r = v s) :
    move e g (collect f) = collect v := by
  subst X Y
  change collect f = collect v
  by_cases h : flat B
  · exact collect_eq h c
  obtain ⟨r,z⟩ := c.exists
  exact congrArg collect (funext fun s => (hf h s r).trans (z.trans (hv h r s)))

omit [SemilatticeSup I] in
theorem constant_of_nonflat (ht : flat T) (a : (paths i j).obj t)
    (h : ¬ flat (b.obj j)) : ∀ r s, b.value a r = b.value a s := by
  apply b.fixed a
  intro e
  subst j
  apply h
  change flat ((b.val _).obj _)
  rw [b.last]
  exact ht

theorem twice {A' B' : Ch k} (a : A = B) (c : X = Y)
    (d : A' = A) (e : B' = X) (z : (sHom A' B').obj t) :
    move a c (move d e z) = move (d.trans a) (e.trans c) z := by
  subst B Y A' B'
  rfl

theorem on_face (f : ⦋m⦌ ⟶ ⦋n+1⦌) (z : (ambient k) _⦋m⦌)
    (h : ∀ r, (ambient k).map f.op (b.val r) = z) :
    (ambient k).map f.op b.simplex = z := by
  have e (x : V.{u} m) : b.obj (act f x) = z.obj (pt x) :=
    congrArg (fun u => u.obj (pt x)) (h (Classical.arbitrary I))
  apply nerve_ext e
  intro x y t a
  let v := ((SimplicialThickening.functor (act f)).map (pt x) (pt y)).app t a
  change move _ _ (collect (b.value v)) = _
  rw [collected_move]
  refine Eq.trans ?_ (collect_const (I := I) _)
  apply congrArg collect
  funext r
  rw [value,twice]
  exact transport (h r) a _ _ rfl rfl

/-- A reindexing identity need only hold above a bound depending on
the indexing simplex and its reindexing. -/
theorem reindex (ht : flat T) (c : Batch I T m) (f : ⦋n+1⦌ ⟶ ⦋m+1⦌)
    (h : ∀ᶠ r in atTop, b.val r = (ambient k).map f.op (c.val r)) :
    b.simplex = (ambient k).map f.op c.simplex := by
  obtain ⟨r,p⟩ := h.exists
  have e (i : V.{u} (n+1)) : b.obj i = c.obj (act f i) :=
    (b.same i r).symm.trans ((congrArg (fun u => u.obj (pt i)) p).trans (c.same _ r))
  apply nerve_ext e
  intro i j t a
  let v := ((SimplicialThickening.functor (act f)).map (pt i) (pt j)).app t a
  apply collected_eq (e i) (e j) _ (b.constant_of_nonflat ht a) (c.constant_of_nonflat ht v)
  filter_upwards [h] with w hw
  rw [value,twice]
  exact transport hw a _ _ (c.same _ w) (c.same _ w)

end Batch

end GLCFoundations.FilteredField.Windows
