import GLCAmitsurOverlapConverse
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Assembling affine overlap maps on a finite product cover

The (i,j) component is Rᵢ ⊗ Mⱼ. The transition from chart j to chart i
takes this component to Rⱼ ⊗ Mᵢ. All tensor products are over A.
-/

open TensorProduct GLCAmitsurOverlap GLCAmitsurOverlapConverse
open GLCAmitsurCoaction (Datum counit invariants)
namespace GLCCurvePairwise
noncomputable section
universe u v w z
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
abbrev Pack {ι : Type u} (T : ι → Type v) := ∀ i, T i

variable (A : Type u) [CommRing A] {ι : Type v} [Finite ι]
  (R : ι → Type w) [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
  (M : ι → Type z) [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]

section Products
variable (N : Type*) [AddCommGroup N] [Module A N]

def split : Pack R ⊗[A] N ≃ₗ[A] ∀ i, R i ⊗[A] N := by
  classical
  letI := Fintype.ofFinite ι
  exact (TensorProduct.comm A _ _).trans <|
    (TensorProduct.piRight A A N R).trans <|
      LinearEquiv.piCongrRight fun i => TensorProduct.comm A N (R i)

theorem split_tmul (b : Pack R) (n : N) (i : ι) :
    split A R N (b ⊗ₜ[A] n) i = b i ⊗ₜ[A] n := rfl

def grid : Pack R ⊗[A] Pack M ≃ₗ[A] ∀ i j, R i ⊗[A] M j := by
  classical
  letI := Fintype.ofFinite ι
  exact (split A R (Pack M)).trans <|
    LinearEquiv.piCongrRight fun i => TensorProduct.piRight A A (R i) M

theorem grid_tmul (b : Pack R) (p : Pack M) (i j : ι) :
    grid A R M (b ⊗ₜ[A] p) i j = b i ⊗ₜ[A] p j := rfl

def pair (i j : ι) : Pack R ⊗[A] Pack M →ₗ[A] R i ⊗[A] M j :=
  (LinearMap.proj j).comp ((LinearMap.proj i).comp (grid A R M).toLinearMap)

theorem pair_ext {x y : Pack R ⊗[A] Pack M}
    (h : ∀ i j, pair A R M i j x = pair A R M i j y) : x = y :=
  (grid A R M).injective (funext fun i => funext fun j => h i j)

def cube : Pack R ⊗[A] (Pack R ⊗[A] Pack M) ≃ₗ[A] ∀ i j k, R i ⊗[A] (R j ⊗[A] M k) := by
  classical
  letI := Fintype.ofFinite ι
  exact (split A R _).trans <| LinearEquiv.piCongrRight fun i =>
    ((grid A R M).lTensor (R i)).trans <|
      (TensorProduct.piRight A A (R i) _).trans <|
        LinearEquiv.piCongrRight fun j => TensorProduct.piRight A A (R i) _

theorem cube_tmul (b : Pack R) (x : Pack R ⊗[A] Pack M) (i j k : ι) :
    cube A R M (b ⊗ₜ[A] x) i j k = b i ⊗ₜ[A] pair A R M j k x := rfl


def triple (i j k : ι) : Pack R ⊗[A] (Pack R ⊗[A] Pack M) →ₗ[A] R i ⊗[A] (R j ⊗[A] M k) :=
  (LinearMap.proj k).comp ((LinearMap.proj j).comp
    ((LinearMap.proj i).comp (cube A R M).toLinearMap))

theorem triple_swap (x : Pack R ⊗[A] (Pack R ⊗[A] Pack M)) (i j k : ι) :
    triple A R M j i k (GLCAmitsurTriple.swap A (Pack R) (Pack M) x) =
      TensorProduct.leftComm A (R i) (R j) (M k) (triple A R M i j k x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b t =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | tmul c p => rfl
end Products

variable [∀ i, Module (R i) (M i)] [∀ i, IsScalarTower A (R i) (M i)]
local notation "E" => (Pack R ⊗[A] Pack M)

def side (i j : ι) (b : R j) : R i ⊗[A] M j →ₗ[A] R i ⊗[A] M j :=
  (b • (LinearMap.id : M j →ₗ[A] M j)).lTensor (R i)

/-- In tensor coordinates the two scalar equations give overlap linearity.
The last equation states the cocycle on all triple tensors in chart order i,j,k. -/
structure Transitions where
  map : ∀ i j, R i ⊗[A] M j ≃ₗ[A] R j ⊗[A] M i
  left : ∀ i j (b : R i) x, map i j (b • x) = side A R M j i b (map i j x)
  right : ∀ i j (c : R j) x, map i j (side A R M i j c x) = c • map i j x
  diagonal : ∀ i x, counit A (R i) (M i) (map i i x) = counit A (R i) (M i) x
  cocycle : ∀ i j k (x : R i ⊗[A] (R j ⊗[A] M k)),
    (map i j).toLinearMap.lTensor (R k)
      (TensorProduct.leftComm A (R i) (R k) (M j) ((map j k).toLinearMap.lTensor (R i) x)) =
    TensorProduct.leftComm A (R j) (R k) (M i)
      ((map i k).toLinearMap.lTensor (R j) (TensorProduct.leftComm A (R i) (R j) (M k) x))

omit [∀ i, Module (R i) (M i)] [∀ i, IsScalarTower A (R i) (M i)] in
theorem pair_smul (b : Pack R) (x : E) (i j : ι) :
    pair A R M i j (b • x) = b i • pair A R M i j x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul c p => rfl

theorem pair_side (b : Pack R) (x : E) (i j : ι) :
    pair A R M i j (rightScalar A (Pack R) (Pack M) b x) =
      side A R M i j (b j) (pair A R M i j x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c p => rfl

theorem diagonal_read (x : E) (i : ι) :
    counit A (Pack R) (Pack M) x i = counit A (R i) (M i) (pair A R M i i x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul c p => rfl

variable (T : Transitions A R M)

def assemble : E →ₗ[A] E :=
  (grid A R M).symm.toLinearMap.comp (LinearMap.pi fun j => LinearMap.pi fun i =>
    (T.map i j).toLinearMap.comp (pair A R M i j))

theorem pair_assemble (x : E) (i j : ι) :
    pair A R M j i (assemble A R M T x) = T.map i j (pair A R M i j x) := by
  simp only [pair, assemble, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearMap.pi_apply, LinearMap.proj_apply]

theorem triple_inner (x : Pack R ⊗[A] E) (i j k : ι) :
    triple A R M i k j ((assemble A R M T).lTensor (Pack R) x) =
      (T.map j k).toLinearMap.lTensor (R i) (triple A R M i j k x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b y =>
    rw [LinearMap.lTensor_tmul]
    change b i ⊗ₜ[A] pair A R M k j (assemble A R M T y) =
      b i ⊗ₜ[A] T.map j k (pair A R M j k y)
    rw [pair_assemble]

/-- All four laws of the published overlap interface follow componentwise. -/
def overlap : Overlap A (Pack R) (Pack M) where
  map := assemble A R M T
  left b x := by
    apply pair_ext
    intro j i
    rw [pair_assemble, pair_smul, T.left, pair_side, pair_assemble]
  right b x := by
    apply pair_ext
    intro j i
    rw [pair_assemble, pair_side, T.right, pair_smul, pair_assemble]
  diagonal x := by
    funext i
    rw [diagonal_read, pair_assemble, T.diagonal, diagonal_read]
  braid x := by
    apply (cube A R M).injective
    funext k j i
    change triple A R M k j i _ = triple A R M k j i _
    rw [triple_inner, triple_swap, triple_inner, triple_swap, triple_inner, triple_swap]
    exact T.cocycle i j k (triple A R M i j k x)

def datum : Datum A (Pack R) (Pack M) :=
  toCoaction A (Pack R) (Pack M) (overlap A R M T)

theorem rho_pair (p : Pack M) (i j : ι) :
    pair A R M j i ((datum A R M T).rho p) =
      T.map i j ((1 : R i) ⊗ₜ[A] p j) :=
  pair_assemble A R M T ((1 : Pack R) ⊗ₜ[A] p) i j

/-- Reconstructing the transition from the coaction recovers every input block. -/
theorem transition_pair (x : E) (i j : ι) :
    pair A R M j i (transition A (Pack R) (Pack M) (datum A R M T) x) =
      T.map i j (pair A R M i j x) := by
  have h : transition A (Pack R) (Pack M) (datum A R M T) = assemble A R M T :=
    ofCoaction_toCoaction_map A (Pack R) (Pack M) (overlap A R M T)
  rw [h, pair_assemble]

theorem invariant_iff (p : Pack M) :
    p ∈ invariants A (Pack R) (Pack M) (datum A R M T) ↔
      ∀ i j, T.map i j ((1 : R i) ⊗ₜ[A] p j) = (1 : R j) ⊗ₜ[A] p i := by
  change (datum A R M T).rho p = (1 : Pack R) ⊗ₜ[A] p ↔ _
  constructor
  · intro h i j
    rw [← rho_pair, h]
    rfl
  · intro h
    apply pair_ext
    intro j i
    rw [rho_pair, h]
    rfl

end
end GLCCurvePairwise
