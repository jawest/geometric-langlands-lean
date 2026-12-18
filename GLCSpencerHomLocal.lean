import GLCSpencerOverlap
import GLCProjectiveDeformWindow
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex

/-! Spencer cochains with values in a copy of the trivial module in degree −1. -/

namespace GLCSpencer.Compare
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

open CategoryTheory CategoryTheory.Limits GLC1.ProjectiveLine.Cartier.Augmentation
open CochainComplex.HomComplex
open scoped ZeroObject
variable (k : Type u) [Field k]
section
variable {R : Type u} [Ring R] (M : Type u) [AddCommGroup M] [Module R M] (D : R)

/-- In degrees 1 and 2 before a common even shift [2]. -/
def freeWindow := window (ShortComplex.mk
    (0 : (0 : ModuleCat R) ⟶ ModuleCat.of R R) (ModuleCat.ofHom (rightD D)) zero_comp)

def idealWindow (R : Type u) [Ring R] [Module R M] := window (ShortComplex.mk
    (0 : (0 : ModuleCat R) ⟶ ModuleCat.of R M) (0 : ModuleCat.of R M ⟶ 0) zero_comp)

/-- The only potentially nonzero component of the Hom differential.
The target differential vanishes and the sign at degree −1 is positive. -/
theorem hom_sign (z : Cochain (freeWindow D) (idealWindow M R) (-1)) :
    (δ (-1) 0 z).v 1 1 rfl = ModuleCat.ofHom (rightD D) ≫ z.v 2 1 rfl := by
  rw [δ_v (-1) 0 rfl z 1 1 rfl 0 2 rfl rfl,
    show (idealWindow M R).d 0 1 = 0 from CochainComplex.of_d _ _ (square _) 0,
    show (freeWindow D).d 1 2 = ModuleCat.ofHom (rightD D) from CochainComplex.of_d _ _ (square _) 1,
    comp_zero,zero_add,Int.negOnePow_zero,one_smul]

variable [Module k M] [SMulCommClass R k M]

def pre : (R →ₗ[R] M) →ₗ[k] (R →ₗ[R] M) where
  toFun f := f.comp (rightD D)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Module k M] [SMulCommClass R k M] in
theorem from_one (f : R →ₗ[R] M) (a : R) : f a = a • f 1 := by
  rw [← map_smul,smul_eq_mul,mul_one]

theorem pre_one (f : R →ₗ[R] M) : pre k M D f 1 = D • f 1 := by
  change f (1 * D) = _
  rw [one_mul,from_one M f D]

end
open GLCLaurent
local notation "P" => Polynomial k
local notation "L" => LaurentPolynomial k
local notation "A" => GLCPolynomialWeyl.finiteOrder k
local notation "B" => GLCLaurent.finiteOrder k
abbrev HP := (A) →ₗ[A] P
abbrev HL := (B) →ₗ[B] L
def readP : HP k ≃ₗ[k] P := LinearMap.ringLmapEquivSelf _ _ _
def readL : HL k ≃ₗ[k] L := LinearMap.ringLmapEquivSelf _ _ _
abbrev dp := pre k (P) (dP k)
abbrev dl := pre k (L) (dL k)

theorem read_dp (f : HP k) : readP k (dp k f) = Polynomial.derivative (readP k f) :=
  (pre_one k (P) (dP k) f).trans (dP_apply k _)

theorem read_dl (f : HL k) : readL k (dl k f) = deriv k (readL k f) :=
  pre_one k (L) (dL k) f

end
end GLCSpencer.Compare
