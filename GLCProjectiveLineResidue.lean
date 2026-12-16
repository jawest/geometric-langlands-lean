import GLCProjectiveLineCechSections
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Čech-level residue duality on the glued two-chart model

For n ≥ 0 the global monomial X^i pairs with the overlap class X^(-1-i)
in twist -n-2. In the zero-chart frame the pairing takes the coefficient
of X⁻¹ in the product. Only the first Čech quotient of this cover is used.
-/

open Polynomial
open LaurentPolynomial (T invert)
set_option warningAsError true
set_option maxHeartbeats 600000

namespace GLC1.ProjectiveLine.Residue
noncomputable section
open Sections Cech

variable (k : Type*) [Field k] (n : ℕ)
local notation "Gₙ" => Global k (n : ℤ)
local notation "Qₙ" => SectionFirst k (-(n : ℤ) - 2)

/-- The surviving exponents for the complementary twist, in dual order. -/
def mode : Fin (n + 1) ≃ Set.Ioo (-(n : ℤ) - 2) (0 : ℤ) where
  toFun i := ⟨-1 - (i.val : ℤ), by constructor <;> omega⟩
  invFun m := ⟨(-1 - m.val).toNat, by
    obtain ⟨_, _⟩ := m.property
    omega⟩
  left_inv i := by apply Fin.ext; dsimp; omega
  right_inv m := by
    obtain ⟨_, _⟩ := m.property
    apply Subtype.ext
    dsimp
    omega

def coefficients : Gₙ ≃ₗ[k] (Fin (n + 1) → k) :=
  (globalDegreeEquiv k n).trans
    ((LinearEquiv.ofEq _ _ degreeLT_succ_eq_degreeLE.symm).trans (degreeLTEquiv k (n + 1)))

def globalBasis : Basis (Fin (n + 1)) k Gₙ :=
  (Pi.basisFun k _).map (coefficients k n).symm

theorem globalBasis_apply (i : Fin (n + 1)) :
    (globalDegreeEquiv k n (globalBasis k n i)).val = X ^ i.val := by
  let p : degreeLE k n := ⟨X ^ i.val, mem_degreeLE.mpr
    ((degree_X_pow_le _).trans (WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ i.isLt)))⟩
  have h : coefficients k n ((globalDegreeEquiv k n).symm p) = Pi.basisFun k _ i := by
    funext j
    change (globalDegreeEquiv k n ((globalDegreeEquiv k n).symm p)).val.coeff j.val = _
    rw [LinearEquiv.apply_symm_apply, Pi.basisFun_apply, Pi.single_apply]
    simp [p, coeff_X_pow, Fin.ext_iff, eq_comm]
  rw [globalBasis, Basis.map_apply, ← h, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

def quotientBasis : Basis (Set.Ioo (-(n : ℤ) - 2) (0 : ℤ)) k Qₙ :=
  (Pi.basisFun k _).map (sectionNormalForm k _).symm

theorem quotientBasis_apply (m : Set.Ioo (-(n : ℤ) - 2) (0 : ℤ)) :
    quotientBasis k n m = Submodule.Quotient.mk ((overlapCoordinate k).symm (T m.val)) := by
  apply (sectionNormalForm k _).injective
  rw [quotientBasis, Basis.map_apply, LinearEquiv.apply_symm_apply, Pi.basisFun_apply]
  funext j
  rw [sectionNormalForm_mk, LinearEquiv.apply_symm_apply]
  exact congrFun (window_T k _ m).symm j

/-- Each global section defines a functional on the first Čech quotient.
The coefficient formula on arbitrary representatives is proved below. -/
def pairing : Gₙ ≃ₗ[k] Module.Dual k Qₙ :=
  (globalBasis k n).equiv (quotientBasis k n).dualBasis (mode n)

theorem pairing_basis (i j : Fin (n + 1)) :
    pairing k n (globalBasis k n i) (quotientBasis k n (mode n j)) =
      if j = i then 1 else 0 := by
  rw [pairing, Basis.equiv_apply, Basis.dualBasis_apply_self]
  simp only [(mode n).injective.eq_iff]

theorem pairing_globalBasis (i : Fin (n + 1)) (q : Qₙ) :
    pairing k n (globalBasis k n i) q = sectionNormalForm k _ q (mode n i) := by
  rw [pairing, Basis.equiv_apply, Basis.dualBasis_apply]
  exact Pi.basisFun_repr k _ (sectionNormalForm k _ q) (mode n i)

/-- The transposed pairing is also a linear equivalence. -/
def transpose : Qₙ ≃ₗ[k] Module.Dual k Gₙ :=
  (quotientBasis k n).equiv (globalBasis k n).dualBasis (mode n).symm

theorem transpose_apply (q : Qₙ) (s : Gₙ) : transpose k n q s = pairing k n s q := by
  have h : (transpose k n).toLinearMap = (pairing k n).toLinearMap.flip := by
    apply (quotientBasis k n).ext
    intro m
    apply (globalBasis k n).ext
    intro i
    change transpose k n (quotientBasis k n m) (globalBasis k n i) =
      pairing k n (globalBasis k n i) (quotientBasis k n m)
    rw [transpose, pairing, Basis.equiv_apply, Basis.equiv_apply, Basis.dualBasis_apply_self,
      Basis.dualBasis_apply_self]
    simp only [← Equiv.apply_eq_iff_eq_symm_apply, eq_comm (a := m)]
  exact LinearMap.congr_fun (LinearMap.congr_fun h q) s

/-- Coefficient of X⁻¹ in the zero-frame Laurent product. -/
def residue (p : k[X]) (f : LaurentPolynomial k) : k := (p.toLaurent * f) (-1)

private def residueFunctional (f : LaurentPolynomial k) : Module.Dual k Gₙ where
  toFun s := (toLaurentAlg (globalDegreeEquiv k n s).val * f) (-1)
  map_add' s t := by
    rw [map_add, Submodule.coe_add, map_add, add_mul]
    rfl
  map_smul' a s := by
    rw [map_smul, Submodule.coe_smul_of_tower, map_smul, smul_mul_assoc]
    rfl

/-- Evaluation on every representative is the residue of its product
with the global section, both written in the zero chart. -/
theorem pairing_mk (s : Gₙ) (f : Intersection k) :
    pairing k n s (Submodule.Quotient.mk f) =
      residue k (globalDegreeEquiv k n s).val (overlapCoordinate k f) := by
  have h : transpose k n (Submodule.Quotient.mk f) =
      residueFunctional k n (overlapCoordinate k f) := by
    apply (globalBasis k n).ext
    intro i
    rw [transpose_apply, pairing_globalBasis, sectionNormalForm_mk]
    change overlapCoordinate k f (-1 - (i.val : ℤ)) =
      ((globalDegreeEquiv k n (globalBasis k n i)).val.toLaurent * overlapCoordinate k f) (-1)
    rw [globalBasis_apply, toLaurent_X_pow, mul_comm]
    exact ((AddMonoidAlgebra.mul_single_apply (overlapCoordinate k f) 1 (i.val : ℤ) (-1)).trans
      (mul_one _)).symm
  rw [← transpose_apply, h]
  rfl

/-- Reading the global section from the infinity chart instead produces
the same Laurent factor after the verified change of frame. -/
theorem pairing_mk_infinity (s : Gₙ) (f : Intersection k) :
    pairing k n s (Submodule.Quotient.mk f) =
      (invert (globalEquiv k n s).val.2.toLaurent * T n * overlapCoordinate k f : LaurentPolynomial k) (-1) := by
  rw [pairing_mk, residue]
  have h : (globalDegreeEquiv k n s).val.toLaurent =
      invert (globalEquiv k n s).val.2.toLaurent * T n :=
    (mem_matching _ _).mp (globalEquiv k n s).property
  rw [h]

/-- Adding a boundary from the actual section difference preserves the residue. -/
theorem residue_add_boundary (s : Gₙ) (f : Intersection k)
    (t : Chart k TwoChart.Side.zero × Chart k TwoChart.Side.infinity) :
    residue k (globalDegreeEquiv k n s).val
        (overlapCoordinate k (f + sectionDifference k (-(n : ℤ) - 2) t)) =
      residue k (globalDegreeEquiv k n s).val (overlapCoordinate k f) := by
  have h : (Submodule.Quotient.mk (sectionDifference k (-(n : ℤ) - 2) t) : Qₙ) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨t, rfl⟩
  rw [← pairing_mk, ← pairing_mk, Submodule.Quotient.mk_add, h, add_zero]

theorem residue_difference (p : degreeLE k n) (a b : k[X]) :
    residue k p.val (difference k (-(n : ℤ) - 2) (a, b)) = 0 := by
  let t := (Equalizer.polynomial k TwoChart.Side.zero a,
    Equalizer.polynomial k TwoChart.Side.infinity b)
  have h := residue_add_boundary k n ((globalDegreeEquiv k n).symm p) 0 t
  dsimp only [t] at h
  rw [zero_add, overlapCoordinate_difference, LinearEquiv.apply_symm_apply, map_zero] at h
  exact h.trans (by simp [residue])

/-- Both summands of k[X] + X^(-n-2) k[X⁻¹] are separately annihilated. -/
theorem residue_subspaces (p : degreeLE k n) (a b : k[X]) :
    residue k p.val a.toLaurent = 0 ∧
      residue k p.val (invert b.toLaurent * T (-(n : ℤ) - 2)) = 0 := by
  constructor
  · simpa only [difference_apply, map_zero, zero_mul, sub_zero] using
      residue_difference k n p a 0
  · simpa only [difference_apply, map_zero, map_neg, neg_mul, sub_neg_eq_add, zero_add] using
      residue_difference k n p 0 (-b)

end
end GLC1.ProjectiveLine.Residue
