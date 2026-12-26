import GLCJetGlueTransport
import GLCJetOverlapControl

/-! A two-open test of effective matrix descent with the signed order-two
correction from the nonlinear change of frame as the shear parameter. -/
open TensorProduct MvPolynomial GLCSecondOrderControl
namespace GLCJet.Glue
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1600
set_option synthInstance.maxHeartbeats 210000

open LocalChart Overlap FrameNatural SecondDiagonal.Test ChartComparison ChartForms Rectangle
variable {B U : Type} [CommRing B] [CommRing U] [Algebra B U]
  {m : Type} [Fintype m] [DecidableEq m]

def column (B U m : Type) [CommRing B] [CommRing U] [Algebra B U]
    [Fintype m] [DecidableEq m] : (m → B) →ₗ[B] (m → U) :=
  ((piScalarRight B U U m).restrictScalars B).toLinearMap.comp (TensorProduct.mk B U _ 1)

theorem column_apply (x : m → B) : column B U m x = (algebraMap B U) ∘ x := by
  change piScalarRight B U U m ((1:U) ⊗ₜ[B] x) = _
  simp only [piScalarRight_apply,piScalarRightHom_tmul,Algebra.smul_def,mul_one]
  rfl

theorem test_descent {R : Type} [CommRing R] {q : Set R} [Finite q] (hq : Ideal.span q = ⊤)
    (u : R →+* B) (hu : Function.Injective u)
    (W : q → Type) [∀ i, CommRing (W i)] [∀ i, Algebra B (W i)]
    [∀ i, IsLocalization.Away (u i.val) (W i)] (T : (Matrix m m B)ˣ) :
    ∃ E : (m → B) ≃ₗ[B] (m → B), (∀ x, E x = T.val.mulVecLin x) ∧
      ∀ i x, (algebraMap B (W i)) ∘ E x =
        (T.val.map (algebraMap B (W i))).mulVecLin (algebraMap B (W i) ∘ x) := by
  let l (i : q) := column B (W i) m
  letI loc (i : q) : IsLocalizedModule (.powers (u i.val)) (l i) :=
    IsLocalizedModule.of_linearEquiv _ (TensorProduct.mk B (W i) _ 1)
      ((piScalarRight B (W i) (W i) m).restrictScalars B)
  let A (i : q) := act B (T.val.map (algebraMap B (W i)))
    (T.isUnit.map (algebraMap B (W i)).mapMatrix)
  have he (i : q) (x : m → B) : l i (T.val.mulVecLin x) = A i (l i x) := by
    unfold l
    rw [column_apply,column_apply]
    exact mv _ _ _
  have matchAll (x : m → B) (i j : q) (y : m → B) (c : B) (h : l i y = c • A i (l i x)) :
      ∃ n : ℕ, u i.val ^ n • l j y = u i.val ^ n • (c • A j (l j x)) := by
    rw [← he,← map_smul] at h
    obtain ⟨⟨_,n,rfl⟩,hn⟩ := (IsLocalizedModule.eq_iff_exists (.powers (u i.val)) (l i)).mp h
    refine ⟨n,?_⟩
    rw [← he,← map_smul,← map_smul,← map_smul]
    exact congrArg (l j) hn
  obtain ⟨E,hE,_⟩ := descend hq u hu _ l l A matchAll
  refine ⟨E,fun x => ?_,fun i x => ?_⟩
  · apply Module.eq_of_isLocalized_span (u '' q) (by rw [← Ideal.map_span,hq,Ideal.map_top])
      (fun i => LocalizedModule (.powers i.val) (m → B))
      (fun i => LocalizedModule.mkLinearMap (.powers i.val) (m → B))
    rintro ⟨_,i,hi,rfl⟩
    letI : IsLocalizedModule (.powers (u i)) (l ⟨i,hi⟩) := loc ⟨i,hi⟩
    exact (IsLocalizedModule.eq_iff_exists _ _).mpr
      ((IsLocalizedModule.eq_iff_exists (.powers (u i)) (l ⟨i,hi⟩)).mp ((hE _ x).trans (he _ x).symm))
  · simpa only [l,column_apply] using (show l i (E x) =
      (T.val.map (algebraMap B (W i))).mulVecLin (l i x) from hE i x)

local notation "Z" => Jets ℚ P 2
def opens : Set P := {X 0, denominator}

theorem nonzero :
    ∃ E : (Fin 2 → Z) ≃ₗ[Z] (Fin 2 → Z),
      (∀ (i : opens) x, pair ℚ P (Localization.Away i.val) 2 ∘ E x =
        ((FrameNatural.move changeEntry).val.map (pair ℚ P (Localization.Away i.val) 2)).mulVecLin
          (pair ℚ P (Localization.Away i.val) 2 ∘ x)) ∧
      sample (E ![1,0] 1) = -(s*t) ∧
      pair ℚ P (Localization.Away denominator) 2 (E ![1,0] 1) ≠ 0 := by
  letI : Finite opens := (Set.finite_singleton _).insert _
  have hs : Ideal.span opens = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    have h₁ : denominator ∈ Ideal.span opens := Ideal.subset_span (by simp [opens])
    have h₂ : X 0 ∈ Ideal.span opens := Ideal.subset_span (by simp [opens])
    simpa [denominator] using (Ideal.span opens).sub_mem h₁ h₂
  let W (i : opens) := Jets ℚ (Localization.Away i.val) 2
  letI alg (i : opens) : Algebra Z (W i) := (pair ℚ P (Localization.Away i.val) 2).toAlgebra
  letI loc (i : opens) : IsLocalization.Away (LocalChart.left ℚ P 2 i.val) (W i) :=
    local_pair ℚ P 2 (Localization.Away i.val) _
  obtain ⟨E,hE,h⟩ := test_descent hs (LocalChart.left ℚ P 2).toRingHom
    (Function.LeftInverse.injective (show Function.LeftInverse (aug ℚ P 2)
      (LocalChart.left ℚ P 2) from aug_left ℚ P 2)) W (FrameNatural.move changeEntry)
  refine ⟨E,h,?_⟩
  have eq : E ![1,0] 1 = changeEntry := by
    rw [hE]
    simp [FrameNatural.move,Matrix.transvection,Matrix.stdBasisMatrix,Matrix.one_apply,
      Matrix.mulVec, dotProduct,Fin.sum_univ_two]
    rfl
  rw [eq]
  exact signed_open

end
end GLCJet.Glue
