import GLCEtalePolynomialFaces
import GLCJetMultiIndex

/-! Principal parts of a formally étale polynomial chart, in total degree. -/
namespace GLCJet.Atlas
open MvPolynomial MixedPairCoordinates CoefficientJet
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 1600
set_option maxRecDepth 2400

open MultiParts (Index indices)
attribute [local instance] indices

variable (k : Type u) [CommRing k] (σ : Type u) (B : Type u) [CommRing B] [Algebra k B]
variable [Algebra (MvPolynomial σ k) B] [IsScalarTower k (MvPolynomial σ k) B]
variable [Algebra.FormallyEtale (MvPolynomial σ k) B]
local notation "J" => LocalChart.Jets k B
local notation "L" => LocalChart.left k B
local notation "R" => LocalChart.right k B
local notation "E" => etalePairCoordinateEquiv k σ B

def coord (i : σ) : B := algebraMap (MvPolynomial σ k) B (X i)

def delta (n : ℕ) (i : σ) : J n := R n (coord k σ B i) - L n (coord k σ B i)

def word (n : ℕ) (d : σ →₀ ℕ) : J n := d.prod fun i r => delta k σ B n i ^ r

theorem left_image (n : ℕ) (f : B) : E n (L n f) = Ideal.Quotient.mk _ (C f) :=
  EtalePolynomialFaces.zero_endpoint_pair_coordinate k σ B n f

theorem delta_image (n : ℕ) (i : σ) :
    E n (delta k σ B n i) = Ideal.Quotient.mk _ (X i) := by
  rw [delta,LocalChart.left,LocalChart.right,AlgHom.comp_apply,AlgHom.comp_apply,← map_sub]
  exact etalePairCoordinate_signed k σ B n i

theorem word_image (n : ℕ) (d : σ →₀ ℕ) :
    E n (word k σ B n d) = Ideal.Quotient.mk _ (monomial d 1) := by
  rw [word,MvPolynomial.monomial_eq,map_one,one_mul]
  simp only [Finsupp.prod,map_prod,map_pow,delta_image]

variable [DecidableEq σ]

theorem above (n : ℕ) (d : σ →₀ ℕ) (h : n < d.degree) : word k σ B n d = 0 := by
  apply (E n).injective
  rw [word_image,map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_le_pow_right h (monomial_mem_vars_power B σ d 1))

def read (n : ℕ) (d : Index σ n) : J n →ₗ[B] B where
  toFun z := lowCoeff B σ (n+1) d.val (Nat.lt_succ_of_le d.property) (E n z)
  map_add' y z := by rw [map_add,map_add]
  map_smul' a z := by
    have ha : a • z = L n a * z := Algebra.smul_def a z
    rw [ha,map_mul (E n),left_image,RingHom.id_apply,smul_eq_mul]
    obtain ⟨p,h⟩ := Ideal.Quotient.mk_surjective (E n z)
    rw [← h,← map_mul]
    exact coeff_C_mul _ _ _

theorem read_word (n : ℕ) (d : Index σ n) (e : σ →₀ ℕ) :
    read k σ B n d (word k σ B n e) = if e = d.val then 1 else 0 := by
  change lowCoeff B σ (n+1) d.val (Nat.lt_succ_of_le d.property) (E n (word k σ B n e)) = _
  rw [word_image]
  exact coeff_monomial _ _ _

theorem read_ext (n : ℕ) (y z : J n)
    (h : ∀ d : Index σ n, read k σ B n d y = read k σ B n d z) : y = z := by
  apply (E n).injective
  exact lowCoeff_ext B σ (n+1) _ _ fun d hd => h ⟨d,Nat.le_of_lt_succ hd⟩

variable [Finite σ]

theorem assemble (n : ℕ) (f : Index σ n → B) (d : Index σ n) :
    read k σ B n d (∑ e : Index σ n, f e • word k σ B n e.val) = f d := by
  rw [map_sum]
  simp only [map_smul,read_word,smul_eq_mul,mul_ite,mul_one,mul_zero,Subtype.val_inj]
  simp

def coordinates (n : ℕ) : J n ≃ₗ[B] Index σ n → B where
  toFun z d := read k σ B n d z
  invFun f := ∑ d : Index σ n, f d • word k σ B n d.val
  map_add' y z := funext fun d => map_add (read k σ B n d) y z
  map_smul' a z := funext fun d => map_smul (read k σ B n d) a z
  left_inv z := read_ext k σ B n _ z (assemble k σ B n fun d => read k σ B n d z)
  right_inv f := funext (assemble k σ B n f)

def basis (n : ℕ) : Basis (Index σ n) B (J n) :=
  Basis.ofEquivFun (coordinates k σ B n)

theorem basis_apply (n : ℕ) (d : Index σ n) : basis k σ B n d = word k σ B n d.val := by
  apply (basis k σ B n).repr.injective
  apply Finsupp.ext
  intro e
  rw [Basis.repr_self,Finsupp.single_apply,basis,Basis.ofEquivFun_repr_apply]
  change _ = read k σ B n e _
  simp only [read_word,Subtype.val_inj]

theorem dual_apply (n : ℕ) (d : Index σ n) :
    (basis k σ B n).dualBasis d = read k σ B n d := by
  apply LinearMap.ext
  intro z
  rw [Basis.dualBasis_apply,basis,Basis.ofEquivFun_repr_apply]
  rfl

theorem expand (n : ℕ) (z : J n) :
    ∑ d : Index σ n, read k σ B n d z • word k σ B n d.val = z :=
  (coordinates k σ B n).left_inv z

end
end GLCJet.Atlas
