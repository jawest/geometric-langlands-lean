import GLCSpencerDgPull

/-! The two-sided coordinate change and its chain equation on the doubled Spencer generators. -/

namespace GLCSpencer.LocalDg
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 110000

open GLC1.ProjectiveLine MatCup TwoChart Cech
open GLCLaurent LaurentPolynomial
variable (k : Type u) [Field k]
local notation "P" => Polynomial k
local notation "L" => LaurentPolynomial k
local notation "A" => GLCPolynomialWeyl.finiteOrder k
local notation "B" => GLCLaurent.finiteOrder k

section
variable {R : Type u} [Ring R] [Algebra k R]

def block (a : R) := Two.twice k (rightD a)

theorem block_mul (a b : R) : (block k a).comp (block k b) = block k (b*a) := by
  apply LinearMap.ext
  intro x
  apply (Two.coords k R R).injective
  funext i
  rw [LinearMap.comp_apply,block,block,block,Two.twice_apply,Two.twice_apply,Two.twice_apply]
  exact mul_assoc _ _ _

theorem block_one : block k (1 : R) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply (Two.coords k R R).injective
  funext i
  rw [block,Two.twice_apply]
  exact mul_one _
end

def forward (i : Side.{u}) := block k (mulL k (invJac k i))
def backward (i : Side.{u}) := block k (mulL k (jac k i))

theorem frame_cancel (i : Side.{u}) :
    (forward k i).comp (backward k i) = LinearMap.id ∧
    (backward k i).comp (forward k i) = LinearMap.id := by
  constructor
  · rw [forward,backward,block_mul,← map_mul,mul_comm,jac_cancel,map_one,block_one]
  · rw [forward,backward,block_mul,← map_mul,jac_cancel,map_one,block_one]

variable [CharZero k]

def opRes : Side.{u} → (A) →ₐ[k] (B)
  | .zero => restrict k
  | .infinity => restrictInfinity k

theorem opRes_mul (i : Side.{u}) (p : P) :
    opRes k i (mulP k p) = mulL k (Forms.chartRing k i p) := by
  cases i
  · exact restrict_mul k p
  · rw [opRes,restrictInfinity_eq,restrict_mul]
    apply Subtype.ext
    rw [change_val]
    exact conjugate_mult k _

theorem frame_chain (i : Side.{u}) :
    (block k (dL k)).comp (forward k i) = block k (opRes k i (dP k)) := by
  rw [forward,block_mul]
  cases i
  · rw [opRes,restrict_d,invJac,map_one,one_mul]
  · exact congrArg (block k) (infinity_d k).symm

end
end GLCSpencer.LocalDg
