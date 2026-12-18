import GLCSpencerTwoTensor
import GLCProjectiveMatProduct

/-! All operator-linear maps between tensor copies, with output row and input column in that order. -/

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

abbrev Hom (R M : Type u) [Ring R] [Algebra k R] [AddCommGroup M] [Module k M]
    [Module R M] [SMulCommClass k R M] := Twin k R →ₗ[R] Twin k M

def insert (R : Type u) [Ring R] [Algebra k R] (j : Fin 2) : R →ₗ[R] Twin k R :=
  (coords k R R).symm.toLinearMap.comp (LinearMap.single R (fun _ : Fin 2 => R) j)

theorem insert_coord (j : Fin 2) (x : R) :
    coords k R R (insert k R j x) = Pi.single j x := (coords k R R).apply_symm_apply _

def entryOf (f : Hom k R M) (i j : Fin 2) : R →ₗ[R] M :=
  (LinearMap.proj i).comp ((coords k R M).toLinearMap.comp (f.comp (insert k R j)))

def assemble (a : Mat (R →ₗ[R] M)) : Hom k R M :=
  (coords k R M).symm.toLinearMap.comp
    ((LinearMap.pi (fun i => (a i 0).comp (LinearMap.proj 0) +
      (a i 1).comp (LinearMap.proj 1))).comp (coords k R R).toLinearMap)

theorem assembled (a : Mat (R →ₗ[R] M)) (x : Twin k R) (i : Fin 2) :
    coords k R M (assemble k a x) i =
    a i 0 (coords k R R x 0) + a i 1 (coords k R R x 1) :=
  congrFun ((coords k R M).apply_symm_apply _) i

theorem decompose (x : Twin k R) :
    insert k R 0 (coords k R R x 0) + insert k R 1 (coords k R R x 1) = x := by
  apply (coords k R R).injective
  rw [map_add,insert_coord,insert_coord]
  funext i
  fin_cases i <;> simp [Pi.single_apply]

theorem expand (f : Hom k R M) (x : Twin k R) (i : Fin 2) :
    coords k R M (f x) i =
      entryOf k f i 0 (coords k R R x 0) + entryOf k f i 1 (coords k R R x 1) := by
  have h := congrArg (fun z => coords k R M (f z) i) (decompose k x)
  dsimp only at h
  rw [map_add,map_add] at h
  exact h.symm

def entries (R M : Type u) [Ring R] [Algebra k R] [AddCommGroup M] [Module k M]
    [Module R M] [SMulCommClass k R M] : Hom k R M ≃+ Mat (R →ₗ[R] M) where
  toFun f := Matrix.of (entryOf k f)
  invFun := assemble k
  left_inv f := by
    apply LinearMap.ext
    intro x
    apply (coords k R M).injective
    funext i
    rw [assembled,expand k f]
    rfl
  right_inv a := by
    apply Matrix.ext
    intro i j
    apply LinearMap.ext
    intro x
    change coords k R M (assemble k a (insert k R j x)) i = a i j x
    rw [assembled,insert_coord]
    fin_cases j <;> simp [Pi.single_apply]
  map_add' f g := by
    apply Matrix.ext
    intro i j
    apply LinearMap.ext
    intro x
    exact congrFun (map_add (coords k R M) (f (insert k R j x)) (g (insert k R j x))) i

end
end GLCSpencer.Two
