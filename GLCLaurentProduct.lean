import GLCProjectiveLineForms

/-!
# Logarithmic forms under multiplication of Laurent coordinates

The group ring k[ℤ × ℤ] is the two-variable Laurent algebra. Its characters
have logarithmic Kähler differentials additive in the signed weight.
-/

open KaehlerDifferential
open LaurentPolynomial (T)
open GLC1.ProjectiveLine GLC1.ProjectiveLine.Forms

set_option warningAsError true
set_option maxHeartbeats 600000

namespace GLCLaurentProduct
noncomputable section
universe u
variable (k : Type u) [Field k]

abbrev R := AddMonoidAlgebra k (ℤ × ℤ)
local notation "L" => LaurentPolynomial k

def χ (w : ℤ × ℤ) : R k := Finsupp.single w 1

theorem χ_add (v w : ℤ × ℤ) : χ k (v + w) = χ k v * χ k w := by
  unfold χ
  rw [AddMonoidAlgebra.single_mul_single, one_mul]

theorem χ_zero : χ k 0 = 1 := rfl

/-- X ↦ X₁ X₂. -/
def mu : L →ₐ[k] R k :=
  AddMonoidAlgebra.mapDomainAlgHom k k
    (show ℤ →+ (ℤ × ℤ) from ⟨⟨fun n => (n, n), rfl⟩, fun _ _ => rfl⟩)

def first : L →ₐ[k] R k :=
  AddMonoidAlgebra.mapDomainAlgHom k k
    (show ℤ →+ (ℤ × ℤ) from ⟨⟨fun n => (n, 0), rfl⟩, by intros; simp⟩)

def second : L →ₐ[k] R k :=
  AddMonoidAlgebra.mapDomainAlgHom k k
    (show ℤ →+ (ℤ × ℤ) from ⟨⟨fun n => (0, n), rfl⟩, by intros; simp⟩)

def diag : R k →ₐ[k] L :=
  AddMonoidAlgebra.mapDomainAlgHom k k
    (show (ℤ × ℤ) →+ ℤ from
      ⟨⟨fun w => w.1 + w.2, by simp⟩, fun _ _ => by simp; abel⟩)

def atOne : L →ₐ[k] k := AddMonoidAlgebra.lift k ℤ k 1

theorem mu_T (n : ℤ) : mu k (T n) = χ k (n, n) := Finsupp.mapDomain_single
theorem first_T (n : ℤ) : first k (T n) = χ k (n, 0) := Finsupp.mapDomain_single
theorem second_T (n : ℤ) : second k (T n) = χ k (0, n) := Finsupp.mapDomain_single
theorem diag_χ (w : ℤ × ℤ) : diag k (χ k w) = T (w.1 + w.2) := Finsupp.mapDomain_single
theorem atOne_T (n : ℤ) : atOne k (T n) = 1 := by
  rw [atOne, T, AddMonoidAlgebra.lift_single, one_smul]
  rfl

def logX : Ω[L⁄k] := (T (-1) : L) • D k L (T 1)

/-- dlog of a Laurent character. -/
def logWeight : (ℤ × ℤ) →+ Ω[R k⁄k] where
  toFun w := χ k (-w) • D k (R k) (χ k w)
  map_zero' := by rw [χ_zero, Derivation.map_one_eq_zero, smul_zero]
  map_add' v w := by
    rw [χ_add k v, Derivation.leibniz, smul_add, smul_smul, smul_smul,
      ← χ_add, ← χ_add, show -(v + w) + v = -w by abel,
      show -(v + w) + w = -v by abel, add_comm]

theorem logWeight_apply (w : ℤ × ℤ) :
    logWeight k w = χ k (-w) • D k (R k) (χ k w) := rfl

theorem first_log : pullForm k (first k) (logX k) = logWeight k (1, 0) := by
  rw [logX, pullForm_smul, pullForm_D, first_T, first_T]
  rfl

theorem second_log : pullForm k (second k) (logX k) = logWeight k (0, 1) := by
  rw [logX, pullForm_smul, pullForm_D, second_T, second_T]
  rfl

theorem mu_log : pullForm k (mu k) (logX k) =
    logWeight k (1, 0) + logWeight k (0, 1) := by
  rw [logX, pullForm_smul, pullForm_D, mu_T, mu_T, ← map_add]
  rfl

theorem atOne_log : pullForm k (atOne k) (logX k) = 0 := by
  rw [logX, pullForm_smul, pullForm_D, atOne_T, atOne_T, Derivation.map_one_eq_zero, smul_zero]

theorem diag_log : pullForm k (diag k) (logWeight k (1, 0)) = logX k ∧
    pullForm k (diag k) (logWeight k (0, 1)) = logX k := by
  constructor <;> rw [logWeight_apply, pullForm_smul, pullForm_D, diag_χ, diag_χ] <;> rfl

end
end GLCLaurentProduct
