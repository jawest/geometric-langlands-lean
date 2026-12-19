import GLCPairRectTest
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.EqualRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

open CoherentNerve.Span.Under
variable [SSet.Quasicategory S]

theorem fill43 (a b c e : S _⦋3⦌)
    (h01 : S.δ 0 b = S.δ 0 a)
    (h02 : S.δ 0 c = S.δ 1 a)
    (h04 : S.δ 0 e = S.δ 3 a)
    (h12 : S.δ 1 c = S.δ 1 b)
    (h14 : S.δ 1 e = S.δ 3 b)
    (h24 : S.δ 2 e = S.δ 3 c) :
    ∃ x : S _⦋4⦌, S.δ 0 x = a ∧ S.δ 1 x = b ∧ S.δ 2 x = c ∧ S.δ 4 x = e := by
  let w : Fan S (3 : Fin 5) :=
    { face := fun j _ => ![a,b,c,a,e ] j
      overlap := by
        intro p q h hp hq
        fin_cases p <;> fin_cases q <;>
          first | exact (hp rfl).elim | exact (hq rfl).elim | exact (absurd h (by decide)) |
            exact h01 | exact h02 | exact h04 | exact h12 | exact h14 | exact h24 }
  obtain ⟨x,h⟩ := w.fill (by decide) (by decide)
  exact ⟨x,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 4 (by decide)⟩

omit [SSet.Quasicategory S] in
theorem same (a : S _⦋3⦌) : S.δ 0 (S.δ 1 a) = S.δ 0 (S.δ 0 a) :=
  S.δ_comp_δ_apply (i:=0) (j:=0) (by decide) a

end GLCFoundations.EqualRect
