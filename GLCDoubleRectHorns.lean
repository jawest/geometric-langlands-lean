import GLCPathRectTest
import GLCSpanHornFaces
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

open CoherentNerve.Span.Under
variable [SSet.Quasicategory S]

theorem fill31 (a c d : S _⦋2⦌)
    (h02 : S.δ 0 c = S.δ 1 a)
    (h03 : S.δ 0 d = S.δ 2 a)
    (h23 : S.δ 2 d = S.δ 2 c) :
    ∃ x : S _⦋3⦌, S.δ 0 x = a ∧ S.δ 2 x = c ∧ S.δ 3 x = d := by
  let w : Fan S (1 : Fin 4) :=
    { face := fun j _ => ![a,a,c,d ] j
      overlap := by
        intro p q h hp hq
        fin_cases p <;> fin_cases q <;>
          first | exact (hp rfl).elim | exact (hq rfl).elim | exact (absurd h (by decide)) |
            exact h02 | exact h03 | exact h23 }
  obtain ⟨x,h⟩ := w.fill (by decide) (by decide)
  exact ⟨x,h 0 (by decide),h 2 (by decide),h 3 (by decide)⟩

theorem fill32 (a b d : S _⦋2⦌)
    (h01 : S.δ 0 b = S.δ 0 a)
    (h03 : S.δ 0 d = S.δ 2 a)
    (h13 : S.δ 1 d = S.δ 2 b) :
    ∃ x : S _⦋3⦌, S.δ 0 x = a ∧ S.δ 1 x = b ∧ S.δ 3 x = d := by
  let w : Fan S (2 : Fin 4) :=
    { face := fun j _ => ![a,b,a,d ] j
      overlap := by
        intro p q h hp hq
        fin_cases p <;> fin_cases q <;>
          first | exact (hp rfl).elim | exact (hq rfl).elim | exact (absurd h (by decide)) |
            exact h01 | exact h03 | exact h13 }
  obtain ⟨x,h⟩ := w.fill (by decide) (by decide)
  exact ⟨x,h 0 (by decide),h 1 (by decide),h 3 (by decide)⟩

theorem fill41 (a c d e : S _⦋3⦌)
    (h02 : S.δ 0 c = S.δ 1 a)
    (h03 : S.δ 0 d = S.δ 2 a)
    (h04 : S.δ 0 e = S.δ 3 a)
    (h23 : S.δ 2 d = S.δ 2 c)
    (h24 : S.δ 2 e = S.δ 3 c)
    (h34 : S.δ 3 e = S.δ 3 d) :
    ∃ x : S _⦋4⦌, S.δ 0 x = a ∧ S.δ 2 x = c ∧ S.δ 3 x = d ∧ S.δ 4 x = e := by
  let w : Fan S (1 : Fin 5) :=
    { face := fun j _ => ![a,a,c,d,e ] j
      overlap := by
        intro p q h hp hq
        fin_cases p <;> fin_cases q <;>
          first | exact (hp rfl).elim | exact (hq rfl).elim | exact (absurd h (by decide)) |
            exact h02 | exact h03 | exact h04 | exact h23 | exact h24 | exact h34 }
  obtain ⟨x,h⟩ := w.fill (by decide) (by decide)
  exact ⟨x,h 0 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)⟩

theorem fill42 (a b d e : S _⦋3⦌)
    (h01 : S.δ 0 b = S.δ 0 a)
    (h03 : S.δ 0 d = S.δ 2 a)
    (h04 : S.δ 0 e = S.δ 3 a)
    (h13 : S.δ 1 d = S.δ 2 b)
    (h14 : S.δ 1 e = S.δ 3 b)
    (h34 : S.δ 3 e = S.δ 3 d) :
    ∃ x : S _⦋4⦌, S.δ 0 x = a ∧ S.δ 1 x = b ∧ S.δ 3 x = d ∧ S.δ 4 x = e := by
  let w : Fan S (2 : Fin 5) :=
    { face := fun j _ => ![a,b,a,d,e ] j
      overlap := by
        intro p q h hp hq
        fin_cases p <;> fin_cases q <;>
          first | exact (hp rfl).elim | exact (hq rfl).elim | exact (absurd h (by decide)) |
            exact h01 | exact h03 | exact h04 | exact h13 | exact h14 | exact h34 }
  obtain ⟨x,h⟩ := w.fill (by decide) (by decide)
  exact ⟨x,h 0 (by decide),h 1 (by decide),h 3 (by decide),h 4 (by decide)⟩

end GLCFoundations.DoubleRect
