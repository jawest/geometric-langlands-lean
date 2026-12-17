import GLCProjectiveAugmentWindow

/-! An exact three-term sequence yields an acyclic bounded cochain complex. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Augmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

open scoped ZeroObject
variable {C : Type*} [Category C] [Abelian C]

theorem short_acyclic {S : ShortComplex C} (h : S.ShortExact) :
    ∀ i, (window S).ExactAt i := by
  have test (i : ℤ) :
      (window S).ExactAt (i+1) ↔
        (ShortComplex.mk _ _ (square S i)).Exact := by
    rw [HomologicalComplex.exactAt_iff' _ i (i+1) (i+1+1)
      (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl)]
    change (ShortComplex.mk _ _ ((window S).d_comp_d i (i+1) (i+1+1))).Exact ↔ _
    simp only [window, CochainComplex.of_d]
  rintro (_|_)
  · rename_i n
    match n with
    | 0 =>
      apply (test (-1)).mpr
      apply (ShortComplex.exact_iff_mono _ (by rfl)).mpr
      exact h.mono_f
    | 1 => exact (test 0).mpr h.exact
    | 2 =>
      apply (test 1).mpr
      apply (ShortComplex.exact_iff_epi _ (by rfl)).mpr
      exact h.epi_g
    | _+3 => exact ShortComplex.exact_of_isZero_X₂ _ (isZero_zero C)
  · exact ShortComplex.exact_of_isZero_X₂ _ (isZero_zero C)

variable {A B : C} (v : A ⟶ B)
def quotient : ShortComplex C := ShortComplex.mk
  (biprod.lift (𝟙 A) v)
  (biprod.snd - biprod.fst ≫ v)
  (by simp [Preadditive.comp_sub])

def quotientSplit : (quotient v).Splitting where
  r := biprod.fst
  s := biprod.inr
  f_r := biprod.lift_fst _ _
  s_g := by simp [quotient, Preadditive.comp_sub]
  id := by
    apply biprod.hom_ext <;> simp [quotient, Preadditive.add_comp, Preadditive.sub_comp]

theorem quotient_acyclic : ∀ i, (window (quotient v)).ExactAt i :=
  short_acyclic (quotientSplit v).shortExact

end
end GLC1.ProjectiveLine.Cartier.Augmentation
