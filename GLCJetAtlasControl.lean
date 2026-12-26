import GLCJetAtlasPlane
import GLCJetAtlasProduct

/-! The moving coefficient distinguishes left-after-right from the reverse
order already on the nonlinear plane. -/
namespace GLCJet.Atlas
open MvPolynomial
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1600
set_option synthInstance.maxHeartbeats 160000
variable (k : Type u) [CommRing k] (σ : Type u) (B : Type u) [CommRing B] [Algebra k B]
variable [Algebra (MvPolynomial σ k) B] [IsScalarTower k (MvPolynomial σ k) B]
variable [Algebra.FormallyEtale (MvPolynomial σ k) B] [DecidableEq σ]

def partialAt (i : σ) : Dist k B 1 :=
  read k σ B 1 ⟨Finsupp.single i 1,by rw [Finsupp.degree_single]⟩

theorem partial_coord (i j : σ) :
    partialAt k σ B i (LocalChart.right k B 1 (coord k σ B j)) =
      if j = i then 1 else 0 := by
  have eq : LocalChart.right k B 1 (coord k σ B j) =
      word k σ B 1 (Finsupp.single j 1) + LocalChart.left k B 1 (coord k σ B j) := by
    rw [word,Finsupp.prod_single_index (by simp),pow_one,delta,sub_add_cancel]
  have nz : (0 : σ →₀ ℕ) ≠ Finsupp.single i 1 := by
    intro h
    have hx := congrArg (fun f : σ →₀ ℕ => f i) h
    simp at hx
  have he : (Finsupp.single j (1 : ℕ) = Finsupp.single i 1) ↔ j = i := by
    constructor
    · intro h
      by_contra neq
      have hx := congrArg (fun f : σ →₀ ℕ => f i) h
      simp [Finsupp.single_apply,neq] at hx
    · rintro rfl; rfl
  rw [eq,partialAt,map_add,read_word,read_left]
  simp only [he,nz,if_false,add_zero]

attribute [local instance] planeEtale altAlg altTower altEtale
local notation "P" => MvPolynomial (Fin 2) ℚ
local notation "U" => partialAt ℚ Bool P false
local notation "V" => (coord ℚ Bool P false • partialAt ℚ Bool P true)
local notation "z" => LocalChart.right ℚ P 2 (coord ℚ Bool P true)

/-- In coordinates (u,v), Dᵤ ∘ uDᵥ takes v to one and uDᵥ ∘ Dᵤ takes
v to zero. Both transported formulas are evaluated on the same right endpoint. -/
theorem wrong_order :
    compose ℚ Bool P 1 1 U V z = 1 ∧
    compose ℚ (Fin 2) P 1 1 V U z = 0 ∧
    compose ℚ (Fin 2) P 1 1 U V ≠ compose ℚ (Fin 2) P 1 1 V U := by
  have a : compose ℚ Bool P 1 1 U V z = 1 := by
    rw [compose_eval,LinearMap.smul_apply,partial_coord,if_pos rfl,smul_eq_mul,mul_one,
      partial_coord,if_pos rfl]
  have b : compose ℚ (Fin 2) P 1 1 V U z = 0 := by
    rw [compose_eval,partial_coord,if_neg (by decide),map_zero,map_zero]
  refine ⟨a,b,?_⟩
  intro h
  rw [independent ℚ Bool P (Fin 2),h,b] at a
  exact zero_ne_one a

end
end GLCJet.Atlas
