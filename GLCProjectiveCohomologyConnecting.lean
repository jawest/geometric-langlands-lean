import GLCProjectiveCohomologySections
import GLCProjectiveCohomologyBoundary

/-! The sheaf connecting map is defined by the derived extension class. Its kernel is exactly the image on global sections. -/

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace GLC1.ProjectiveLine.Cohomology
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

open Abelian
variable {X : TopCat.{u}} {S : ShortComplex (Ab X)} (h : S.ShortExact)

def connecting : Global S.X₃ →+ H S.X₁ 1 :=
  (boundary (integers X) h).comp (eval S.X₃).symm.toAddMonoidHom

theorem connecting_zero (x : Global S.X₃) :
    connecting h x = 0 ↔ ∃ y : Global S.X₂, S.g.val.app (op ⊤) y = x := by
  change boundary (integers X) h ((eval S.X₃).symm x) = 0 ↔ _
  rw [boundary_zero]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨eval S.X₂ g, by rw [← eval_comp, hg, AddEquiv.apply_symm_apply]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(eval S.X₂).symm y, (eval S.X₃).injective (by
      rw [eval_comp, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply])⟩

theorem connecting_surj (hv : Subsingleton (H S.X₂ 1)) :
    Function.Surjective (connecting h) :=
  (boundary_surj (integers X) h hv).comp (eval S.X₃).symm.surjective

include h in
theorem vanish_next (n : ℕ) (h₂ : Subsingleton (H S.X₂ (n + 1)))
    (h₃ : Subsingleton (H S.X₃ n)) : Subsingleton (H S.X₁ (n + 1)) :=
  higher (integers X) h n h₂ h₃

end
end GLC1.ProjectiveLine.Cohomology
