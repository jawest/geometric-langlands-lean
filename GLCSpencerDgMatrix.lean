import GLCSpencerTwoMaps

/-! Right multiplication in each operator entry. Matrix factors occur in the ordinary order because the scalar multipliers commute. -/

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

def matrix (a : Mat S) : Two.Hom k R R :=
  (Two.entries k R R).symm (Matrix.of fun i j => rightD (μ (a i j)))

theorem matrix_entry (a : Mat S) (i j : Fin 2) :
    Two.entries k R R (matrix μ a) i j = rightD (μ (a i j)) := by
  rw [matrix,AddEquiv.apply_symm_apply]
  rfl

theorem entry_comp (f g : Two.Hom k R R) (i j : Fin 2) (x : R) :
    Two.entries k R R (f.comp g) i j x =
    Two.entries k R R f i 0 (Two.entries k R R g 0 j x) +
    Two.entries k R R f i 1 (Two.entries k R R g 1 j x) :=
  Two.expand k f (g (Two.insert k R j x)) i

theorem matrix_mul (a b : Mat S) :
    (matrix μ a).comp (matrix μ b) = matrix μ (a * b) := by
  apply (Two.entries k R R).injective
  apply Matrix.ext
  intro i j
  apply LinearMap.ext
  intro x
  rw [entry_comp,matrix_entry,matrix_entry,matrix_entry,matrix_entry,matrix_entry,
    Matrix.mul_apply,Fin.sum_univ_two,mul_comm (a i 0),mul_comm (a i 1),map_add,map_mul,map_mul]
  simp only [rightD,LinearMap.mulRight_apply,mul_add,mul_assoc]

theorem matrix_add (a b : Mat S) : matrix μ (a+b) = matrix μ a + matrix μ b := by
  apply (Two.entries k R R).injective
  apply Matrix.ext
  intro i j
  rw [map_add,Matrix.add_apply,matrix_entry,matrix_entry,matrix_entry,Matrix.add_apply,map_add]
  exact LinearMap.ext fun x => mul_add x _ _

theorem matrix_one : matrix μ 1 = LinearMap.id := by
  apply (Two.entries k R R).injective
  apply Matrix.ext
  intro i j
  apply LinearMap.ext
  intro x
  rw [matrix_entry,Matrix.one_apply]
  change x * μ (if i = j then 1 else 0) = Two.coords k R R (Two.insert k R j x) i
  rw [Two.insert_coord]
  by_cases h : i = j <;> simp [Pi.single_apply,h]

theorem matrix_commutator (D : R) (d : S → S)
    (h : ∀ p, μ p * D - D * μ p = -μ (d p)) (a : Mat S) :
    (Two.twice k (rightD D)).comp (matrix μ a) - (matrix μ a).comp (Two.twice k (rightD D)) =
      -matrix μ (a.map d) := by
  apply (Two.entries k R R).injective
  apply Matrix.ext
  intro i j
  rw [map_sub (Two.entries k R R),map_neg (Two.entries k R R),Matrix.sub_apply,Matrix.neg_apply,Two.post,Two.precompose,
    matrix_entry,matrix_entry,Matrix.map_apply]
  apply LinearMap.ext
  intro x
  change x * μ (a i j) * D - x * D * μ (a i j) = -(x * μ (d (a i j)))
  rw [mul_assoc,mul_assoc,← mul_sub,h,mul_neg]

end
end GLCSpencer.LocalDg
