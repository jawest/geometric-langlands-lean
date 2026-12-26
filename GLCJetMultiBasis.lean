import GLCJetLowCoefficient
import GLCTriplePolynomialJetFaces
import Mathlib.LinearAlgebra.Dual.Basis

/-! Bounded multi-index coordinates for actual polynomial principal parts.
All orders use total degree. -/
namespace GLCJet.MultiParts
open MvPolynomial PolyCoordinates CoefficientJet
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 1600
set_option maxRecDepth 2400

abbrev Index (σ : Type v) (n : ℕ) := {d : σ →₀ ℕ // d.degree ≤ n}

variable (k : Type u) [CommRing k] (σ : Type v)
local notation "A" => P k σ
local notation "J" => LocalChart.Jets k A
local notation "L" => LocalChart.left k A
local notation "R" => LocalChart.right k A
local notation "E" => truncatedCoordinateEquiv k σ

def delta (n : ℕ) (i : σ) : J n := R n (X i) - L n (X i)

def word (n : ℕ) (d : σ →₀ ℕ) : J n := d.prod fun i r => delta k σ n i ^ r

theorem left_image (n : ℕ) (f : A) : E n (L n f) = Ideal.Quotient.mk _ (C f) :=
  congrArg (Ideal.Quotient.mk _) (diagonalCoordinate_lower k σ f)

theorem right_image (n : ℕ) (f : A) :
    E n (R n f) = Ideal.Quotient.mk _ (lawRight k σ f) :=
  congrArg (Ideal.Quotient.mk _) (diagonalCoordinate_upper k σ f)

theorem delta_image (n : ℕ) (i : σ) :
    E n (delta k σ n i) = Ideal.Quotient.mk _ (X i) := by
  rw [delta,LocalChart.left,LocalChart.right,AlgHom.comp_apply,AlgHom.comp_apply,← map_sub]
  exact truncatedCoordinate_signed k σ n i

theorem word_image (n : ℕ) (d : σ →₀ ℕ) :
    E n (word k σ n d) = Ideal.Quotient.mk _ (monomial d 1) := by
  rw [word,MvPolynomial.monomial_eq,map_one,one_mul]
  simp only [Finsupp.prod,map_prod,map_pow,delta_image]

variable [DecidableEq σ]

theorem above (n : ℕ) (d : σ →₀ ℕ) (h : n < d.degree) : word k σ n d = 0 := by
  apply (E n).injective
  rw [word_image,map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_le_pow_right h (monomial_mem_vars_power A σ d 1))

def read (n : ℕ) (d : Index σ n) : J n →ₗ[A] A where
  toFun z := lowCoeff A σ (n+1) d.val (Nat.lt_succ_of_le d.property) (E n z)
  map_add' y z := by rw [map_add,map_add]
  map_smul' a z := by
    have ha : a • z = L n a * z := Algebra.smul_def a z
    rw [ha,map_mul (E n),left_image,RingHom.id_apply,smul_eq_mul]
    obtain ⟨p,h⟩ := Ideal.Quotient.mk_surjective (E n z)
    rw [← h,← map_mul]
    exact coeff_C_mul _ _ _

theorem read_word (n : ℕ) (d : Index σ n) (e : σ →₀ ℕ) :
    read k σ n d (word k σ n e) = if e = d.val then 1 else 0 := by
  change lowCoeff A σ (n+1) d.val (Nat.lt_succ_of_le d.property) (E n (word k σ n e)) = _
  rw [word_image]
  exact coeff_monomial _ _ _

theorem read_ext (n : ℕ) (y z : J n)
    (h : ∀ d : Index σ n, read k σ n d y = read k σ n d z) : y = z := by
  apply (E n).injective
  exact lowCoeff_ext A σ (n+1) _ _ fun d hd => h ⟨d,Nat.le_of_lt_succ hd⟩

variable [Finite σ]

local instance indices (n : ℕ) : Fintype (Index σ n) :=
  (Finsupp.finite_of_degree_le (σ := σ) n).fintype

theorem assemble (n : ℕ) (f : Index σ n → A) (d : Index σ n) :
    read k σ n d (∑ e : Index σ n, f e • word k σ n e.val) = f d := by
  rw [map_sum]
  simp only [map_smul,read_word,smul_eq_mul,mul_ite,mul_one,mul_zero,Subtype.val_inj]
  simp

def coordinates (n : ℕ) : J n ≃ₗ[A] Index σ n → A where
  toFun z d := read k σ n d z
  invFun f := ∑ d : Index σ n, f d • word k σ n d.val
  map_add' y z := funext fun d => map_add (read k σ n d) y z
  map_smul' a z := funext fun d => map_smul (read k σ n d) a z
  left_inv z := read_ext k σ n _ z (assemble k σ n fun d => read k σ n d z)
  right_inv f := funext (assemble k σ n f)

def basis (n : ℕ) : Basis (Index σ n) A (J n) :=
  Basis.ofEquivFun (coordinates k σ n)

theorem basis_apply (n : ℕ) (d : Index σ n) : basis k σ n d = word k σ n d.val := by
  apply (basis k σ n).repr.injective
  apply Finsupp.ext
  intro e
  rw [Basis.repr_self,Finsupp.single_apply,basis,Basis.ofEquivFun_repr_apply]
  change _ = read k σ n e _
  simp only [read_word,Subtype.val_inj]

theorem dual_apply (n : ℕ) (d : Index σ n) :
    (basis k σ n).dualBasis d = read k σ n d := by
  apply LinearMap.ext
  intro z
  rw [Basis.dualBasis_apply,basis,Basis.ofEquivFun_repr_apply]
  rfl

theorem expand (n : ℕ) (z : J n) :
    ∑ d : Index σ n, read k σ n d z • word k σ n d.val = z :=
  (coordinates k σ n).left_inv z

end
end GLCJet.MultiParts
