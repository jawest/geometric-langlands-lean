import GLCSpencerTwoEntries
import GLCSpencerHomLocal

/-! The Hom differential and augmentation on the tensor resolution are the matrices of the scalar operators. -/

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

theorem twice_insert (f : R →ₗ[R] R) (j : Fin 2) (x : R) :
    twice k f (insert k R j x) = insert k R j (f x) := by
  apply (coords k R R).injective
  funext i
  rw [twice_apply,insert_coord,insert_coord]
  by_cases h : i = j <;> simp [Pi.single_apply,h]

theorem post (f : Hom k R R) (p : R →ₗ[R] M) (i j : Fin 2) :
    entries k R M ((twice k p).comp f) i j = p.comp (entries k R R f i j) := by
  apply LinearMap.ext
  intro x
  exact twice_apply k p (f (insert k R j x)) i

theorem precompose (f : Hom k R M) (p : R →ₗ[R] R) (i j : Fin 2) :
    entries k R M (f.comp (twice k p)) i j = (entries k R M f i j).comp p := by
  apply LinearMap.ext
  intro x
  change coords k R M (f (twice k p (insert k R j x))) i =
    coords k R M (f (insert k R j (p x))) i
  rw [twice_insert]

theorem pre_matrix [SMulCommClass R k M] (f : Hom k R M) (d : R) :
    entries k R M (f.comp (twice k (rightD d))) =
      (Compare.pre k M d).mapMatrix (entries k R M f) :=
  Matrix.ext fun i j => precompose k f (rightD d) i j

open CategoryTheory CategoryTheory.Limits GLC1.ProjectiveLine.Cartier.Augmentation
open CochainComplex.HomComplex
open scoped ZeroObject

def resolution {R : Type u} [Ring R] [Algebra k R] (d : R) :=
  window (ShortComplex.mk (0 : (0 : ModuleCat R) ⟶ ModuleCat.of R (Twin k R))
    (ModuleCat.ofHom (twice k (rightD d))) zero_comp)

/-- Common even shift suppressed, as in the rank-one calculation. -/
theorem hom_differential [SMulCommClass R k M] (d : R)
    (z : Cochain (resolution k d) (Compare.idealWindow (Twin k M) R) (-1)) :
    entries k R M ((δ (-1) 0 z).v 1 1 rfl).hom =
      (Compare.pre k M d).mapMatrix (entries k R M (z.v 2 1 rfl).hom) := by
  rw [δ_v (-1) 0 rfl z 1 1 rfl 0 2 rfl rfl,
    show (Compare.idealWindow (Twin k M) R).d 0 1 = 0 from
      CochainComplex.of_d _ _ (Cartier.Augmentation.square _) 0,
    show (resolution k d).d 1 2 = ModuleCat.ofHom (twice k (rightD d)) from
      CochainComplex.of_d _ _ (Cartier.Augmentation.square _) 1,
    comp_zero,zero_add,Int.negOnePow_zero,one_smul]
  exact pre_matrix k _ d

end
end GLCSpencer.Two
