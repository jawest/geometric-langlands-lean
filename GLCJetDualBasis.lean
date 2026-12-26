import GLCJetWeylOrbit
import Mathlib.LinearAlgebra.Dual.Basis

/-! The actual left principal parts basis and its dual in one variable. -/
namespace GLCJet.PolynomialLine.Action.Dual
open CoefficientJet PolyCoordinates MvPolynomial Finset
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1800
set_option maxRecDepth 3000

local notation "J" => LocalChart.Jets ℚ B
local notation "L" => LocalChart.left ℚ B
local notation "P" => LocalChart.right ℚ B

theorem smul_eq (n : ℕ) (b : B) (z : J n) : b • z = L n b * z :=
  Algebra.smul_def b z

theorem read_smul (n : ℕ) (i : Fin (n+1)) (b : B) (z : J n) :
    readAt n i (b • z) = b * readAt n i z := by
  let E := truncatedCoordinateEquiv ℚ (Fin 1) n
  have hb : E (L n b) = Ideal.Quotient.mk _ (C b) :=
    congrArg (Ideal.Quotient.mk _) (diagonalCoordinate_lower ℚ (Fin 1) b)
  let c := lowCoeff B (Fin 1) (n+1) (Finsupp.single 0 i.val)
    (by rw [Finsupp.degree_single]; exact i.isLt)
  change c (E (b • z)) = b * c (E z)
  rw [smul_eq,map_mul,hb]
  obtain ⟨p,h⟩ := Ideal.Quotient.mk_surjective (E z)
  rw [← h,← map_mul]
  exact coeff_C_mul _ _ _

theorem read_ext (n : ℕ) (y z : J n)
    (h : ∀ i : Fin (n+1), readAt n i y = readAt n i z) : y = z := by
  apply (truncatedCoordinateEquiv ℚ (Fin 1) n).injective
  apply lowCoeff_ext B (Fin 1) (n+1)
  intro d hd
  have he : d = Finsupp.single 0 (d 0) := by
    apply Finsupp.ext
    intro i
    rw [Subsingleton.elim i 0,Finsupp.single_eq_same]
  have hl : d 0 < n+1 := by rw [he,Finsupp.degree_single] at hd; exact hd
  revert hd
  rw [he]
  intro hd
  exact h ⟨d 0,hl⟩

theorem read_power (n : ℕ) (i : Fin (n+1)) (j : ℕ) (b : B) :
    readAt n i (b • jump n ^ j) = if j = i.val then b else 0 := by
  rw [smul_eq,mul_comm,← smul_eq_mul]
  exact read_term n i j b

theorem assemble (n : ℕ) (f : Fin (n+1) → B) (i : Fin (n+1)) :
    readAt n i (∑ j : Fin (n+1), f j • jump n ^ j.val) = f i := by
  rw [map_sum]
  simp only [read_power,Fin.val_inj]
  simp

def chart (n : ℕ) : J n ≃ₗ[B] Fin (n+1) → B where
  toFun z i := readAt n i z
  invFun f := ∑ j : Fin (n+1), f j • jump n ^ j.val
  map_add' y z := funext fun i => map_add (readAt n i) y z
  map_smul' b z := funext fun i => read_smul n i b z
  left_inv z := read_ext n _ z (assemble n fun j => readAt n j z)
  right_inv f := funext (assemble n f)

def basis (n : ℕ) : Basis (Fin (n+1)) B (J n) :=
  Basis.ofEquivFun (chart n)

theorem basis_apply (n : ℕ) (i : Fin (n+1)) : basis n i = jump n ^ i.val := by
  apply (basis n).repr.injective
  apply Finsupp.ext
  intro j
  rw [Basis.repr_self,Finsupp.single_apply,basis,Basis.ofEquivFun_repr_apply]
  change _ = readAt n j _
  simpa only [one_smul,Fin.val_inj] using (read_power n j i.val 1).symm

theorem dual_apply (n : ℕ) (i : Fin (n+1)) (z : J n) :
    (basis n).dualBasis i z = readAt n i z := by
  rw [Basis.dualBasis_apply,basis,Basis.ofEquivFun_repr_apply]
  rfl

theorem dual_operator (n : ℕ) (i : Fin (n+1)) (f : B) :
    (basis n).dualBasis i (P n f) = (Laws.Q i.val).val f := by
  rw [dual_apply,Laws.eval_Q f n i]

theorem expansion (n : ℕ) (z : J n) :
    ∑ i : Fin (n+1), readAt n i z • jump n ^ i.val = z := (chart n).left_inv z

end
end GLCJet.PolynomialLine.Action.Dual
