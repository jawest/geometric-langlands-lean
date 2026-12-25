import GLCDGExponentialFrame
import GLCProjectiveLineDeRham

open Polynomial CategoryTheory HomologicalComplex
namespace GLCJet.DGExponential
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
local notation "x" => (X : P)
local notation "V" => (ModuleCat.of ℚ P)

def multiply (r : P) : P →ₗ[ℚ] P where
  toFun p := r*p
  map_add' _ _ := mul_add _ _ _
  map_smul' c p := by
    change r*(c • p) = c • (r*p)
    rw [Algebra.mul_smul_comm]

def d : V ⟶ V := ModuleCat.ofHom (multiply (x^2))
def f : V ⟶ V := ModuleCat.ofHom ((aeval (x+x^2) : P →ₐ[ℚ] P).toLinearMap)
def g : V ⟶ V := ModuleCat.ofHom
  ((multiply ((1+x)^2)).comp (aeval (x+x^2) : P →ₐ[ℚ] P).toLinearMap)

theorem edge_square : CommSq g d d f := by
  constructor
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  exact edge_commutes p

theorem step : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
theorem distinct : (-1 : ℤ) ≠ 0 := by decide

def Cplx : CochainComplex (ModuleCat ℚ) ℤ := double d step

/-- The two-term model's semilinear edge as an actual rational cochain map. -/
def edge : Cplx ⟶ Cplx :=
  mkHomFromDouble step distinct
    (g ≫ (doubleXIso₀ d step).inv)
    (f ≫ (doubleXIso₁ d step distinct).inv)
    (by
      dsimp only [Cplx]
      rw [double_d _ _ distinct, Category.assoc, Iso.inv_hom_id_assoc]
      exact edge_square.w_assoc _)
    (by
      intro j _
      dsimp only [Cplx]
      rw [double_d_eq_zero₀ _ _ _ _ distinct.symm, Limits.comp_zero])

theorem edge_minus_component :
    (doubleXIso₀ d step).inv ≫ edge.f (-1) ≫ (doubleXIso₀ d step).hom = g := by
  simp [edge]

theorem edge_zero_component :
    (doubleXIso₁ d step distinct).inv ≫ edge.f 0 ≫ (doubleXIso₁ d step distinct).hom = f := by
  simp [edge]

end
end GLCJet.DGExponential
