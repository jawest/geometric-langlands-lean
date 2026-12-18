import GLCSpencerTwoEntries
import GLCProjectiveMatAction

/-! Constant change of basis on the tensor factors induces the project's conjugation action on all Hom entries. -/

namespace GLCSpencer.Two
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

open GLC1.ProjectiveLine MatCup
variable (k : Type u) [Field k] {R : Type u} [Ring R] [Algebra k R]
variable {M : Type u} [AddCommGroup M] [Module k M] [Module R M] [SMulCommClass k R M]

variable [SMulCommClass R k M]

def basisMap (R M : Type u) [Ring R] [Algebra k R] [AddCommGroup M] [Module k M]
    [Module R M] [SMulCommClass k R M] [SMulCommClass R k M] (a : Mat k) :
    Twin k M →ₗ[R] Twin k M :=
  (coords k R M).symm.toLinearMap.comp
    ((LinearMap.pi fun i => a i 0 • LinearMap.proj 0 + a i 1 • LinearMap.proj 1).comp
      (coords k R M).toLinearMap)

theorem basis_apply (a : Mat k) (x : Twin k M) (i : Fin 2) :
    coords k R M (basisMap k R M a x) i =
      a i 0 • coords k R M x 0 + a i 1 • coords k R M x 1 :=
  congrFun ((coords k R M).apply_symm_apply _) i

theorem basis_insert (a : Mat k) (j i : Fin 2) (x : R) :
    coords k R R (basisMap k R R a (insert k R j x)) i = a i j • x := by
  rw [basis_apply,insert_coord]
  fin_cases j <;> simp [Pi.single_apply]

theorem basis_inverse (a b : Mat k) (hab : a * b = 1) (x : Twin k M) :
    basisMap k R M a (basisMap k R M b x) = x := by
  apply (coords k R M).injective
  funext i
  have h (j : Fin 2) : a i 0 * b 0 j + a i 1 * b 1 j = (1 : Mat k) i j := by
    rw [← hab, Matrix.mul_apply, Fin.sum_univ_two]
  rw [basis_apply,basis_apply,basis_apply,smul_add,smul_add,
    smul_smul,smul_smul,smul_smul,smul_smul,add_add_add_comm,← add_smul,← add_smul,h,h]
  fin_cases i <;> simp [Matrix.one_apply]

theorem left_entries (a : Mat k) (f : Hom k R M) :
    entries k R M ((basisMap k R M a).comp f) = left k a (entries k R M f) := by
  apply Matrix.ext
  intro i j
  apply LinearMap.ext
  intro x
  exact basis_apply k a (f (insert k R j x)) i

theorem right_entries [IsScalarTower k R M] (a : Mat k) (f : Hom k R M) :
    entries k R M (f.comp (basisMap k R R a)) = right k (entries k R M f) a := by
  apply Matrix.ext
  intro i j
  apply LinearMap.ext
  intro x
  change coords k R M (f (basisMap k R R a (insert k R j x))) i =
    a 0 j • entryOf k f i 0 x + a 1 j • entryOf k f i 1 x
  rw [expand,basis_insert,basis_insert,LinearMap.map_smul_of_tower,
    LinearMap.map_smul_of_tower]

theorem conjugate_entries [IsScalarTower k R M] (g : GLtwo k) (f : Hom k R M) :
    entries k R M (((basisMap k R M g.val).comp f).comp (basisMap k R R g.inv)) =
      act k g (entries k R M f) := by
  rw [right_entries,left_entries]
  rfl

end
end GLCSpencer.Two
