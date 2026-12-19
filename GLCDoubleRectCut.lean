import GLCDoubleRectHorns
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.DoubleRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

open SSet (stdSimplex)

abbrev domain := (Δ[3] ⊗ Δ[1] : SSet.{u})

/-- Vertex 1 at time 1 and vertex 2 at time 0 have the same
index, but occur in different panels. -/
def number (i : Fin 4) (j : Fin 2) : Fin 5 :=
  if i = 0 then 0 else if i = 3 then 4 else ⟨i.val + j.val,by omega⟩

theorem number_mono : ∀ (i i' : Fin 4) (j j' : Fin 2), i ≤ i' → j ≤ j' →
    number i j ≤ number i' j' := by decide

def cut (x : domain.{u}.obj t) : t.unop ⟶ ⦋4⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun i => number (x.1.down.toOrderHom i) (x.2.down.toOrderHom i),
      fun _ _ h => number_mono _ _ _ _ (x.1.down.toOrderHom.monotone h)
        (x.2.down.toOrderHom.monotone h)⟩

def Hit (x : domain.{u}.obj t) (a : Fin 4) (b : Fin 2) :=
  ∃ i, x.1.down.toOrderHom i = a ∧ x.2.down.toOrderHom i = b

theorem hit_map {x : domain.{u}.obj t} {a : Fin 4} {b : Fin 2} (f : t ⟶ s)
    (h : Hit (domain.map f x) a b) : Hit x a b := by
  obtain ⟨i,p,q⟩ := h
  exact ⟨f.unop.toOrderHom i,p,q⟩

theorem disjoint {x : domain.{u}.obj t} (h : Hit x 1 1) : ¬ Hit x 2 0 := by
  obtain ⟨i,p,q⟩ := h
  rintro ⟨j,r,l⟩
  rcases le_total i j with a|a
  · have m := x.2.down.toOrderHom.monotone a
    rw [q,l] at m
    exact (by decide : ¬ (1 : Fin 2) ≤ 0) m
  have m := x.1.down.toOrderHom.monotone a
  rw [r,p] at m
  exact (by decide : ¬ (2 : Fin 4) ≤ 1) m

theorem avoid {x : domain.{u}.obj t} (h : ¬ Hit x 1 1) (l : ¬ Hit x 2 0) :
    ∃ f : t.unop ⟶ ⦋3⦌, f ≫ SimplexCategory.δ (2 : Fin 5) = cut x := by
  have v : ∀ i j, number i j = 2 → (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) := by decide
  refine ⟨SimplexCategory.factor_δ (Right.arr (cut x)) 2,
    SimplexCategory.factor_δ_spec (Right.arr (cut x)) 2 ?_⟩
  intro i e
  rcases v (x.1.down.toOrderHom i) (x.2.down.toOrderHom i) e with p|p
  · exact h ⟨i,p⟩
  exact l ⟨i,p⟩

end GLCFoundations.DoubleRect
