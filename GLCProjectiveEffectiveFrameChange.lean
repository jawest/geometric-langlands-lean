import GLCProjectiveEffectiveLiftedFrame

/-! Changes between two reconstructions of the same actual module are
canonical and preserve horizontal comparison squares. -/

open CategoryTheory Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback
namespace GLC1.ProjectiveLine.Effective
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
open Polynomial TwoChart InfLine Cohomology

section Change

variable {C : Type u} [Category C] {S T L₁ L₂ F₁ F₂ : C}
  (a₁ : S ≅ L₁) (a₂ : S ≅ L₂) (c₁ : T ≅ F₁) (c₂ : T ≅ F₂)

theorem horizontal_change (d : S ⟶ T) (d₁ : L₁ ⟶ F₁) (d₂ : L₂ ⟶ F₂)
    (h₁ : d ≫ c₁.hom = a₁.hom ≫ d₁)
    (h₂ : d ≫ c₂.hom = a₂.hom ≫ d₂) :
    d₁ ≫ (c₁.symm ≪≫ c₂).hom = (a₁.symm ≪≫ a₂).hom ≫ d₂ := by
  apply (cancel_epi a₁.hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc a₁.hom d₁, ← h₁, Category.assoc, Iso.hom_inv_id_assoc]
  exact h₂

end Change

section Actual

variable {k : Type u} [Field k] {S T L₁ L₂ F₁ F₂ : (space k).Modules}
  (a₁ : S ≅ L₁) (a₂ : S ≅ L₂) (c₁ : T ≅ F₁) (c₂ : T ≅ F₂)

/-- This specializes to the comparisons arising from any two choices of
lifted chart frames, whenever they realize the same actual connection. -/
theorem actual_horizontal_change (d : underlying S ⟶ underlying T)
    (d₁ : underlying L₁ ⟶ underlying F₁) (d₂ : underlying L₂ ⟶ underlying F₂)
    (h₁ : d ≫ forgetMap c₁.hom = forgetMap a₁.hom ≫ d₁)
    (h₂ : d ≫ forgetMap c₂.hom = forgetMap a₂.hom ≫ d₂) :
    d₁ ≫ forgetMap (c₁.symm ≪≫ c₂).hom =
      forgetMap (a₁.symm ≪≫ a₂).hom ≫ d₂ := by
  let E := SheafOfModules.toSheaf (space k).ringCatSheaf
  change d₁ ≫ E.map (c₁.symm ≪≫ c₂).hom = E.map (a₁.symm ≪≫ a₂).hom ≫ d₂
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp]
  exact horizontal_change (E.mapIso a₁) (E.mapIso a₂) (E.mapIso c₁) (E.mapIso c₂) d d₁ d₂ h₁ h₂

variable (f g : ∀ i : Side.{u}, (pull (chart k i)).obj S ≅ dualChartLine k)

def reconstructionChange :
    glued k (normalizedWeights (extractedTransition f)) ≅
      glued k (normalizedWeights (extractedTransition g)) :=
  (reconstructLine f).symm ≪≫ reconstructLine g

/-- The canonical comparison of the two reconstructed sheaves restricts
to the actual change of coordinates, not to an identity in both frames. -/
theorem reconstructionChange_chart (i : Side.{u}) :
    (chartIso k (normalizedWeights (extractedTransition f)) i).inv ≫
      (pull (chart k i)).map (reconstructionChange f g).hom ≫
      (chartIso k (normalizedWeights (extractedTransition g)) i).hom =
      (f i).inv ≫ (g i).hom := by
  apply (cancel_epi (f i).hom).mp
  calc
    (f i).hom ≫ (chartIso k (normalizedWeights (extractedTransition f)) i).inv ≫
        (pull (chart k i)).map (reconstructionChange f g).hom ≫
        (chartIso k (normalizedWeights (extractedTransition g)) i).hom =
      (pull (chart k i)).map (reconstructLine g).hom ≫
        (chartIso k (normalizedWeights (extractedTransition g)) i).hom := by
      rw [← reconstructLine_chart f i]
      simp only [reconstructionChange, Iso.trans_hom, Iso.symm_hom, Functor.map_comp,
        Category.assoc, Iso.hom_inv_id_assoc]
      rw [← Functor.map_comp_assoc, Iso.hom_inv_id, (pull (chart k i)).map_id S, Category.id_comp]
    _ = (g i).hom := reconstructLine_chart g i
    _ = (f i).hom ≫ (f i).inv ≫ (g i).hom := by simp


end Actual

section LiftedChoices

variable {k : Type u} [Field k] {S : (space k).Modules}
  (P : ∀ i : Side.{u}, ProjectiveChart k S i)
  (m n : ∀ i, Lift (P i).red)

theorem liftedReconstructionChange_chart (i : Side.{u}) :
    let f := fun j => liftedChartFrame (P j) (m j)
    let g := fun j => liftedChartFrame (P j) (n j)
    (chartIso k (normalizedWeights (extractedTransition f)) i).inv ≫
      (pull (chart k i)).map (reconstructionChange f g).hom ≫
      (chartIso k (normalizedWeights (extractedTransition g)) i).hom =
      scale (liftRatio (P i) (m i) (n i)).val.val := by
  dsimp only
  rw [reconstructionChange_chart]
  exact liftedChartFrame_change_scale (P i) (m i) (n i)

end LiftedChoices

section Origin

variable {k : Type u} [Field k]

theorem scalarOrigin_common (c : k) (i : Side.{u}) :
    res k i (step (C c : k[X])).val = (step (LaurentPolynomial.C c)).val := by
  have h : Forms.chartRing k i (C c) = LaurentPolynomial.C c := by
    simpa only [Polynomial.algebraMap_eq, LaurentPolynomial.C_eq_algebraMap] using
      (Forms.chartRing k i).commutes c
  change extend (Forms.chartRing k i) (step (C c : k[X])).val = _
  rw [extend_step _ (map_one (Forms.chartRing k i)), h]

open GLCAffineTildeHomUnique in
theorem scalarOrigin_distinguishes (c : k) (hc : c ≠ 0) :
    ((step (C c : k[X])).val).fst = 1 ∧
      extend (fun p : k[X] => p.eval 0) (step (C c : k[X])).val ≠ 1 ∧
      scale (step (C c : k[X])).val ≠ 𝟙 (dualChartLine k) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    have e := congrArg TrivSqZeroExt.snd h
    change (C c : k[X]).eval 0 = 0 at e
    rw [eval_C] at e
    exact hc e
  · intro h
    have e := congrArg TrivSqZeroExt.snd
      (scale_injective (h.trans (scale_one (R := chartRing k)).symm))
    change (C c : k[X]) = 0 at e
    exact hc (Polynomial.C_injective (e.trans Polynomial.C_0.symm))

end Origin

end
end GLC1.ProjectiveLine.Effective
