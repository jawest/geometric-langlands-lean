import GLCTrackLast

/-! A face with an inflationary retraction admits extension with all parameter tips fixed. -/
open CategoryTheory CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.CoherentThree.Slice.Moving.Reflect
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly
open CoherentNerve.Span (reverse turn clock)
open EndpointPath FiniteSubcomplex.Envelope
variable {p n : ℕ}

theorem pointwise {t : SimplexCategoryᵒᵖ} {x y : (Δ[p] : SSet.{u}).obj t}
    (h : ∀ i, x.down.toOrderHom i = y.down.toOrderHom i) : x = y := by
  apply ULift.ext
  exact (show ∀ a b : t.unop ⟶ ⦋p⦌, (∀ i, a.toOrderHom i = b.toOrderHom i) → a = b from
    by intro a b h; ext i : 3; exact h i) _ _ h

def sweep (e : ⦋p⦌ ⟶ ⦋p⦌) (le : ∀ i, i ≤ e.toOrderHom i) :
    reverse Δ[p] ⊗ I ⟶ reverse (Δ[p] : SSet.{u}) where
  app t a := SSet.stdSimplex.objMk ⟨fun i =>
    if a.2.down.toOrderHom i.rev = 1 then a.1.down.toOrderHom i
    else e.toOrderHom (a.1.down.toOrderHom i), by
      intro i j h
      dsimp only
      split <;> split
      · exact a.1.down.toOrderHom.monotone h
      · exact (a.1.down.toOrderHom.monotone h).trans (le _)
      · rename_i u v
        exact (u (le_antisymm (Fin.le_last _)
          (v.ge.trans (a.2.down.toOrderHom.monotone (Fin.rev_le_rev.mpr h))))).elim
      exact e.toOrderHom.monotone (a.1.down.toOrderHom.monotone h)⟩
  naturality := by
    intro t s θ
    funext a
    apply pointwise
    intro i
    change (if a.2.down.toOrderHom (θ.unop.toOrderHom i.rev) = 1 then
        a.1.down.toOrderHom (θ.unop.toOrderHom i.rev).rev
      else e.toOrderHom (a.1.down.toOrderHom (θ.unop.toOrderHom i.rev).rev)) =
      (if a.2.down.toOrderHom (θ.unop.toOrderHom i.rev).rev.rev = 1 then
        a.1.down.toOrderHom (θ.unop.toOrderHom i.rev).rev
      else e.toOrderHom (a.1.down.toOrderHom (θ.unop.toOrderHom i.rev).rev))
    rw [Fin.rev_rev]

def reflect (a : ⦋n⦌ ⟶ ⦋p⦌) (r : ⦋p⦌ ⟶ ⦋n⦌)
    (back : a ≫ r = 𝟙 _) (le : ∀ i, i ≤ (r ≫ a).toOrderHom i) :
    Closure (SSet.stdSimplex.{u}.map a) where
  r := SSet.stdSimplex.map r
  back := by rw [← CategoryTheory.Functor.map_comp,back,CategoryTheory.Functor.map_id]
  sweep := sweep (r ≫ a) le
  first t z := pointwise (t:=t) (fun _ => rfl)
  last t z := pointwise (t:=t) (fun _ => rfl)
  fixed := by
    intro t z i
    apply pointwise
    intro j
    change (if i.down.toOrderHom j.rev = 1 then a.toOrderHom (z.down.toOrderHom j)
      else (a ≫ r ≫ a).toOrderHom (z.down.toOrderHom j)) = a.toOrderHom (z.down.toOrderHom j)
    rw [← assoc,back,id_comp,ite_self]

open SimplexCategory (δ σ)
def edgeClosure : Closure (SSet.stdSimplex.{u}.map (δ (1 : Fin 3) ≫ δ (2 : Fin 4))) :=
  reflect _ (σ 1 ≫ σ 1) (by ext i : 3; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;> decide)

end GLCFoundations.FilteredField.CoherentThree.Slice.Moving.Reflect
