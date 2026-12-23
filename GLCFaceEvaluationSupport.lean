import GLCFaceEvaluationTensor

open CategoryTheory CategoryTheory.Limits
namespace GLCFaceEvaluationSupport
open GLCSimplexFaces GLCFaceEvaluationTensor GLCFaceResolution
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable {A : Type u} [CommRing A]

theorem base_negative (T : CochainComplex (ModuleCat.{u} A) ℕ) (r : ℤ) (h : r<0) :
    IsZero ((base T).X r) := by
  apply T.isZero_extend_X upGE r
  intro n
  change 0 + (n : ℤ) ≠ r
  omega

theorem simplices_positive (i : Faces) (s : ℤ) (h : 0<s) :
    IsZero ((simplices (A := A) i).X s) := by
  apply ((chains A).obj i).isZero_extend_X upLE s
  intro p
  change 0 - (p : ℤ) ≠ s
  omega

theorem integer_crossing (r s : ℤ) (hr : 0≤r) (hk : r+s<0)
    (hstep : 0≤r+s+1) :
    ∃ n : ℕ, r=(n : ℤ) ∧ s=-(↑(n+1) : ℤ) := by
  refine ⟨r.toNat, (Int.toNat_of_nonneg hr).symm, ?_⟩
  have := Int.toNat_of_nonneg hr
  omega

end
end GLCFaceEvaluationSupport
