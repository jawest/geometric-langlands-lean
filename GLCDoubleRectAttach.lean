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

open CoherentNerve.Span.Under
variable [SSet.Quasicategory S]

theorem fill21 (a c : S _⦋1⦌) (h02 : S.δ 0 c = S.δ 1 a) :
    ∃ x : S _⦋2⦌, S.δ 0 x = a ∧ S.δ 2 x = c := by
  let w : Fan S (1 : Fin 3) :=
    { face := fun j _ => ![a,a,c] j
      overlap := by
        intro p q h hp hq
        fin_cases p <;> fin_cases q <;>
          first | exact (hp rfl).elim | exact (hq rfl).elim | exact (absurd h (by decide)) |
            exact h02 }
  obtain ⟨x,h⟩ := w.fill (by decide) (by decide)
  exact ⟨x,h 0 (by decide),h 2 (by decide)⟩

omit [SSet.Quasicategory S] in
theorem cap (x : S _⦋3⦌) (i : Fin 3) :
    S.δ i (S.δ 3 x) = S.δ 2 (S.δ i.castSucc x) :=
  S.δ_comp_δ_apply (j := 2) (Fin.le_last i) x

/-- Extend the prescribed comparison on 013 across the whole input
tetrahedron. Only inner horns occur. -/
theorem upper (b d : S _⦋3⦌) (h13 : S.δ 1 d = S.δ 2 b) :
    ∃ x : S _⦋4⦌, S.δ 1 x = b ∧ S.δ 3 x = d := by
  have shared : S.δ 0 (S.δ 0 d) = S.δ 1 (S.δ 0 b) :=
    (S.δ_comp_δ_apply (i := 0) (j := 0) (by decide) d).symm.trans
      ((congrArg (S.δ 0) h13).trans (S.δ_comp_δ_apply (i := 0) (j := 1) (by decide) b))
  have meet : S.δ 0 (S.δ 2 (S.δ 0 d)) = S.δ 1 (S.δ 2 (S.δ 0 b)) :=
    (S.δ_comp_δ_apply (i := 0) (j := 1) (by decide) _).trans
      ((congrArg (S.δ 1) shared).trans (S.δ_comp_δ_apply (i := 1) (j := 1) (by decide) _).symm)
  obtain ⟨r,r0,r2⟩ := fill21 _ _ meet
  obtain ⟨a,a0,a2,_⟩ := fill31 _ _ _ shared r0 r2
  obtain ⟨e,e0,e1,e3⟩ := fill32 (S.δ 3 a) (S.δ 3 b) (S.δ 3 d)
    ((cap b 0).trans ((congrArg (S.δ 2) a0.symm).trans (cap a 0).symm))
    ((cap d 0).trans ((congrArg (S.δ 2) a2.symm).trans (cap a 2).symm))
    ((cap d 1).trans ((congrArg (S.δ 2) h13).trans (cap b 2).symm))
  obtain ⟨x,_,x1,x3,_⟩ := fill42 a b d e a0.symm a2.symm e0 h13 e1 e3
  exact ⟨x,x1,x3⟩

/-- A specified strict bottom can be attached once the common
tetrahedron and two overlaps on its sides have been fixed. -/
theorem lower (a c d : S _⦋3⦌) (h02 : S.δ 0 c = S.δ 1 a)
    (h03 : S.δ 0 d = S.δ 2 a) (h23 : S.δ 2 d = S.δ 2 c) :
    ∃ x : S _⦋4⦌, S.δ 0 x = a ∧ S.δ 2 x = c ∧ S.δ 3 x = d := by
  obtain ⟨e,e0,e2,e3⟩ := fill31 (S.δ 3 a) (S.δ 3 c) (S.δ 3 d)
    ((cap c 0).trans ((congrArg (S.δ 2) h02).trans (cap a 1).symm))
    ((cap d 0).trans ((congrArg (S.δ 2) h03).trans (cap a 2).symm))
    ((cap d 2).trans ((congrArg (S.δ 2) h23).trans (cap c 2).symm))
  obtain ⟨x,x0,x2,x3,_⟩ := fill41 a c d e h02 h03 e0 h23 e2 e3
  exact ⟨x,x0,x2,x3⟩

end GLCFoundations.DoubleRect
