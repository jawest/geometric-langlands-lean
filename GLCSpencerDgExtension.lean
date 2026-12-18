import GLCSpencerDgChart

/-! Extension of operator matrices along an algebra map, specified on each free generator. The input and output frame changes act on opposite sides. -/

namespace GLCSpencer.LocalDg
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 110000

open GLC1.ProjectiveLine MatCup
variable {k R S : Type u} [Field k] [Ring R] [Algebra k R] [CommRing S] [Algebra k S]
  (μ : S →ₐ[k] R)
variable {R' S' : Type u} [Ring R'] [Algebra k R'] [CommRing S'] [Algebra k S']
  (ρ : R →ₐ[k] R')

def extend (f : Two.Hom k R R) : Two.Hom k R' R' :=
  (Two.entries k R' R').symm (Matrix.of fun i j => rightD (ρ (value f i j)))

theorem extend_entry (f : Two.Hom k R R) (i j : Fin 2) (x : R) :
    Two.entries k R' R' (extend ρ f) i j (ρ x) = ρ (Two.entries k R R f i j x) := by
  rw [extend,AddEquiv.apply_symm_apply,Matrix.of_apply]
  change ρ x * ρ (Two.entries k R R f i j 1) = _
  rw [← map_mul,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]

theorem extend_neg (f : Two.Hom k R R) : extend ρ (-f) = -extend ρ f := by
  apply (Two.entries k R' R').injective
  apply Matrix.ext
  intro i j
  rw [map_neg (Two.entries k R' R'),extend,extend,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,
    Matrix.neg_apply,Matrix.of_apply,Matrix.of_apply,value,value,map_neg (Two.entries k R R),Matrix.neg_apply,
    LinearMap.neg_apply,map_neg ρ]
  exact LinearMap.ext fun x => mul_neg x _

theorem extend_matrix (ν : S' →ₐ[k] R') (σ : S →ₐ[k] S')
    (h : ∀ p, ρ (μ p) = ν (σ p)) (a : Mat S) :
    extend ρ (matrix μ a) = matrix ν (a.map σ) := by
  apply (Two.entries k R' R').injective
  apply Matrix.ext
  intro i j
  rw [extend,AddEquiv.apply_symm_apply,Matrix.of_apply,value_matrix,h,matrix_entry,Matrix.map_apply]

theorem input_frame (a : Mat S) (j : S) :
    (matrix μ a).comp (Two.twice k (rightD (μ j))) = matrix μ (j • a) := by
  apply (Two.entries k R R).injective
  apply Matrix.ext
  intro r c
  rw [Two.precompose,matrix_entry,matrix_entry,Matrix.smul_apply,smul_eq_mul,map_mul]
  exact LinearMap.ext fun x => mul_assoc x _ _

theorem output_frame (a : Mat S) (j : S) :
    (Two.twice k (rightD (μ j))).comp (matrix μ a) = matrix μ (j • a) := by
  apply (Two.entries k R R).injective
  apply Matrix.ext
  intro r c
  rw [Two.post,matrix_entry,matrix_entry,Matrix.smul_apply,smul_eq_mul,mul_comm j,map_mul]
  exact LinearMap.ext fun x => mul_assoc x _ _

end
end GLCSpencer.LocalDg
