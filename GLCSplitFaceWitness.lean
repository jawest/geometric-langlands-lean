import GLCAmitsurSignedFaces

/-! A split cover whose two overlap restrictions really differ. -/
namespace GLCSplitFaceWitness
open TensorProduct GLCAmitsurAllDegrees GLCAmitsurSignedFaces
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option warningAsError true

private abbrev B := ℚ × ℚ
private abbrev M := ModuleCat.of ℚ ℚ
private abbrev e : B := (1,0)

private def leftValue : B ⊗[ℚ] ℚ →ₗ[ℚ] ℚ :=
  (Algebra.TensorProduct.lift (AlgHom.fst ℚ ℚ ℚ) (AlgHom.id ℚ ℚ)
    (fun _ _ => Commute.all _ _)).toLinearMap

private def mixedValue : B ⊗[ℚ] (B ⊗[ℚ] ℚ) →ₗ[ℚ] ℚ :=
  (Algebra.TensorProduct.lift (AlgHom.fst ℚ ℚ ℚ)
    (Algebra.TensorProduct.lift (AlgHom.snd ℚ ℚ ℚ) (AlgHom.id ℚ ℚ)
      (fun _ _ => Commute.all _ _)) (fun _ _ => Commute.all _ _)).toLinearMap

theorem mixed_first :
    mixedValue (moduleInsert ℚ B M 1 0 (e ⊗ₜ[ℚ] (1 : ℚ))) = 0 := by
  rw [moduleInsert_zero]
  change mixedValue ((1 : B) ⊗ₜ[ℚ] (e ⊗ₜ[ℚ] (1 : ℚ))) = 0
  simp [mixedValue, Algebra.TensorProduct.lift_tmul, e]

theorem mixed_second :
    mixedValue (moduleInsert ℚ B M 1 1 (e ⊗ₜ[ℚ] (1 : ℚ))) = 1 := by
  rw [moduleInsert_succ, moduleInsert_zero]
  change mixedValue (e ⊗ₜ[ℚ] ((1 : B) ⊗ₜ[ℚ] (1 : ℚ))) = 1
  simp [mixedValue, Algebra.TensorProduct.lift_tmul, e]

theorem first_faces_ne : moduleInsert ℚ B M 1 0 ≠ moduleInsert ℚ B M 1 1 := by
  intro h
  have hh := mixed_first
  rw [h, mixed_second] at hh
  exact one_ne_zero hh

theorem signedOverlap :
    mixedValue (δ ℚ B M 1 (e ⊗ₜ[ℚ] (1 : ℚ))) = -1 := by
  rw [← alternating_eq_δ]
  simp [alternating, Fin.sum_univ_two, mixed_first, mixed_second]

end
end GLCSplitFaceWitness
