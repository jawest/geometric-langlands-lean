import GLCJetQuadraticMatrixProduct
import GLCTriplePolynomialJetCoordinates

open Algebra TensorProduct MvPolynomial
open GLCJet.SecondDiagonal GLCJet.TripleCoordinates GLCJet.PolyCoordinates.Quadratic
open scoped GLCJet.TripleCoordinates
namespace GLCJet.TripleCoordinates.Quadratic
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 165000
set_option synthInstance.maxSize 512
variable (k : Type u) [CommRing k] (σ : Type v)
abbrev Q := TJ k σ 2
abbrev J₀ := totalIdeal k (A k σ)

def q : T k σ →+* Q k σ := Ideal.Quotient.mk (J₀ k σ ^ 3)
def positive : Ideal (Q k σ) := Ideal.map (q k σ) (J₀ k σ)

theorem positive_cube : (positive k σ)^3 = ⊥ := by
  rw [positive, ← Ideal.map_pow, q, Ideal.map_quotient_self]

theorem step_source_mem (i : σ) : step01 k σ i ∈ J₀ k σ := by
  change collapse k (A k σ) (p1 k σ (X i) - p0 k σ (X i)) = 0
  rw [map_sub,collapse_point1,collapse_point0,sub_self]

theorem step_middle_mem (i : σ) : step12 k σ i ∈ J₀ k σ := by
  change collapse k (A k σ) (p2 k σ (X i) - p1 k σ (X i)) = 0
  rw [map_sub,collapse_point2,collapse_point1,sub_self]

theorem positive_step01 (i : σ) : q k σ (step01 k σ i) ∈ positive k σ :=
  Ideal.mem_map_of_mem _ (step_source_mem k σ i)

theorem positive_step12 (i : σ) : q k σ (step12 k σ i) ∈ positive k σ :=
  Ideal.mem_map_of_mem _ (step_middle_mem k σ i)

variable {m : Type w}

theorem linear_term_mem {s : Q k σ} (hs : s ∈ positive k σ)
    (U : Matrix m m (Q k σ)) : Order (positive k σ) 1 (s • U) := by
  intro i j
  rw [pow_one,Matrix.smul_apply,smul_eq_mul]
  exact Ideal.mul_mem_right _ _ hs

variable [Fintype m] [DecidableEq m]

/-- Exact shape of the product in the actual order-two triple jet
quotient, before choosing any Taylor coefficients. -/
theorem actual_product (L M Q₁ Q₂ D : Matrix m m (Q k σ))
    (hL : Order (positive k σ) 1 L) (hM : Order (positive k σ) 1 M)
    (hQ₁ : Order (positive k σ) 2 Q₁) (hQ₂ : Order (positive k σ) 2 Q₂)
    (hD : Order (positive k σ) 2 D) :
    (1+L+Q₁)*(1+M+Q₂+D) = 1+L+M+Q₁+Q₂+D+L*M :=
  product_to_order_two (positive k σ) (le_of_eq (positive_cube k σ))
    L M Q₁ Q₂ D hL hM hQ₁ hQ₂ hD

end
end GLCJet.TripleCoordinates.Quadratic
