import GLCFaithfullyFlatComplex
import GLCAmitsurModule
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-! The all-degree augmented Amitsur row, indexed with the base module
in degree zero. First prove the horizontal contraction after tensoring
by the cover. This will be used to totalize bounded-below complexes;
it is not a claim about coherent effectiveness. -/
open CategoryTheory TensorProduct
open scoped TensorProduct
namespace GLCAmitsurAllDegrees
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- Right-associated iterates B⊗...⊗B⊗M, including M in degree zero. -/
def term (M : ModuleCat.{u} A) : ℕ → ModuleCat.{u} A
  | 0 => M
  | n+1 => ModuleCat.of A (B ⊗[A] term M n)

variable (M : ModuleCat.{u} A)
local notation "T" => term A B M

/-- Alternating insertion of the unit, recursively peel the first
coface from the signed sum. -/
def δ : (n : ℕ) → T n →ₗ[A] T (n+1)
  | 0 => GLCAmitsurModule.unit A B M
  | n+1 => by
    change (B ⊗[A] T n) →ₗ[A] B ⊗[A] T (n+1)
    exact (show B ⊗[A] T n →ₗ[A] B ⊗[A] T (n+1) from GLCAmitsurModule.unit A B (T (n+1))) - (δ n).lTensor B

@[simp] theorem δ_zero (m : M) : δ A B M 0 m = (1 : B) ⊗ₜ[A] m := rfl
@[simp] theorem δ_succ (n : ℕ) (b : B) (x : T n) :
    δ A B M (n+1) (b ⊗ₜ[A] x) =
      (1 : B) ⊗ₜ[A] (show T (n+1) from b ⊗ₜ[A] x) - b ⊗ₜ[A] (δ A B M n x) := rfl

/-- All adjacent signed differentials compose to zero. -/
theorem δ_square (n : ℕ) : (δ A B M (n+1)).comp (δ A B M n) = 0 := by
  induction n with
  | zero =>
    apply LinearMap.ext
    intro m
    change δ A B M (0+1) (δ A B M 0 m) = 0
    rw [δ_zero, δ_succ A B M 0 (1 : B) m, δ_zero, sub_self]
  | succ n ih =>
    apply TensorProduct.ext'
    intro b x
    have h := LinearMap.congr_fun ih x
    change δ A B M (n+1) (δ A B M n x) = 0 at h
    change δ A B M (n+1+1) (δ A B M (n+1) (b ⊗ₜ[A] x)) = 0
    rw [δ_succ A B M n b x, map_sub, δ_succ A B M (n+1) 1 (b ⊗ₜ[A] x),
      δ_succ A B M (n+1) b (δ A B M n x), δ_succ A B M n b x, h]
    simp only [TensorProduct.tmul_sub, TensorProduct.tmul_zero, sub_zero]
    abel

/-- Horizontal contraction on the scalar-extended augmented row:
multiply the extra scalar by the first ordinary scalar. -/
def s (n : ℕ) : B ⊗[A] T (n+1) →ₗ[A] B ⊗[A] T n :=
  GLCAmitsurModule.contract A B (T n)

@[simp] theorem s_read (n : ℕ) (a b : B) (x : T n) :
    s A B M n (a ⊗ₜ[A] (b ⊗ₜ[A] x)) = (a*b) ⊗ₜ[A] x :=
  GLCAmitsurModule.contract_tmul A B (T n) a b x

theorem lower_contract :
    (s A B M 0).comp ((δ A B M 0).lTensor B) = LinearMap.id :=
  GLCAmitsurModule.contract_unit A B M

/-- The split homotopy identity holds in EVERY positive horizontal degree.
Crucially no truncation in Čech degree is imposed. -/
theorem upper_contract (n : ℕ) :
    (s A B M (n+1)).comp ((δ A B M (n+1)).lTensor B) +
      ((δ A B M n).lTensor B).comp (s A B M n) = LinearMap.id := by
  apply TensorProduct.ext'
  intro a z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b x =>
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      δ_succ, TensorProduct.tmul_sub, map_sub, s_read, mul_one, LinearMap.id_apply]
    abel
  | add x y hx hy =>
    simp only [TensorProduct.tmul_add, map_add]
    exact congrArg₂ (· + ·) hx hy

/-- Exactness of arbitrary adjacent augmented row differentials after
the cover, then downstairs by faithful flatness. -/
theorem tensor_exact (n : ℕ) :
    Function.Exact ((δ A B M n).lTensor B) ((δ A B M (n+1)).lTensor B) := by
  intro y
  constructor
  · intro h
    have hy := LinearMap.congr_fun (upper_contract A B M n) y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, h, map_zero,
      zero_add, LinearMap.id_apply] at hy
    exact ⟨s A B M n y, hy⟩
  · rintro ⟨x, rfl⟩
    have h := LinearMap.lTensor_comp B (δ A B M (n+1)) (δ A B M n)
    have hx := congrArg (fun l => l x) h
    simpa [δ_square A B M n] using hx.symm

theorem exact_row [Module.FaithfullyFlat A B] (n : ℕ) :
    Function.Exact (δ A B M n) (δ A B M (n+1)) :=
  Module.FaithfullyFlat.lTensor_reflects_exact A B _ _ (tensor_exact A B M n)

/-- The horizontal row resolves zero, with an augmentation in degree 0. -/
def augmented : CochainComplex (ModuleCat.{u} A) ℕ :=
  CochainComplex.of T (fun n => ModuleCat.ofHom (δ A B M n))
    (fun n => ModuleCat.hom_ext (δ_square A B M n))

end
end GLCAmitsurAllDegrees

namespace GLCAmitsurAllDegrees
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
open CategoryTheory TensorProduct
open scoped TensorProduct
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (M : ModuleCat.{u} A)

theorem augmented_d (n : ℕ) :
    (augmented A B M).d n (n+1) = ModuleCat.ofHom (δ A B M n) :=
  CochainComplex.of_d _ _ _ _

/-- The entire augmented row is acyclic, including its initial term. -/
theorem augmented_acyclic [Module.FaithfullyFlat A B] :
    (augmented A B M).Acyclic := by
  intro i
  cases i with
  | zero =>
    rw [HomologicalComplex.exactAt_iff' _ 0 0 1
      (ComplexShape.prev_eq_self' _ 0 (by intro i; change ¬ i+1=0; omega))
      (ComplexShape.next_eq' _ rfl),
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change Function.Exact ((augmented A B M).d 0 0) ((augmented A B M).d 0 1)
    rw [(augmented A B M).shape 0 0 (by decide), augmented_d]
    intro x
    constructor
    · intro hx
      have hi := GLCAmitsurModule.unit_injective A B M
      have he : GLCAmitsurModule.unit A B M x = GLCAmitsurModule.unit A B M 0 := by
        rw [map_zero]
        exact hx
      exact ⟨0, by rw [map_zero, hi he]⟩
    · rintro ⟨y, rfl⟩
      simp
  | succ n =>
    rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+1+1)
      (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl),
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change Function.Exact ((augmented A B M).d n (n+1)) ((augmented A B M).d (n+1) (n+1+1))
    rw [augmented_d, augmented_d]
    exact exact_row A B M n

variable {M} {N : ModuleCat.{u} A}

/-- Iterate scalar extension on a supplied module morphism. -/
def termMap (f : M ⟶ N) : (n : ℕ) → term A B M n →ₗ[A] term A B N n
  | 0 => f.hom
  | n+1 => (termMap f n).lTensor B

@[simp] theorem termMap_zero (f : M ⟶ N) (x : M) : termMap A B f 0 x = f x := rfl
@[simp] theorem termMap_succ (f : M ⟶ N) (n : ℕ) (b : B) (x : term A B M n) :
    termMap A B f (n+1) (b ⊗ₜ[A] x) = b ⊗ₜ[A] termMap A B f n x := rfl

theorem δ_natural (f : M ⟶ N) (n : ℕ) :
    (δ A B N n).comp (termMap A B f n) =
      (termMap A B f (n+1)).comp (δ A B M n) := by
  induction n with
  | zero =>
    apply LinearMap.ext
    intro x
    rfl
  | succ n ih =>
    apply TensorProduct.ext'
    intro b x
    change δ A B N (n+1) (termMap A B f (n+1) (b ⊗ₜ[A] x)) =
      termMap A B f (n+2) (δ A B M (n+1) (b ⊗ₜ[A] x))
    rw [termMap_succ, δ_succ, δ_succ, map_sub, termMap_succ, termMap_succ, termMap_succ]
    exact congrArg (fun y => (1 : B) ⊗ₜ[A] (show term A B N (n+1) from b ⊗ₜ[A] termMap A B f n x) - b ⊗ₜ[A] y)
      (LinearMap.congr_fun ih x)

/-- Naturality of the first-two-factor contraction: this is the
unsigned equality which permits vertical cross terms to cancel later. -/
theorem s_natural (f : M ⟶ N) (n : ℕ) :
    ((termMap A B f n).lTensor B).comp (s A B M n) =
      (s A B N n).comp ((termMap A B f (n+1)).lTensor B) := by
  apply TensorProduct.ext'
  intro a z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b x =>
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, s_read, termMap_succ]
  | add x y hx hy =>
    simp only [TensorProduct.tmul_add, map_add]
    exact congrArg₂ (· + ·) hx hy

def rowMap (f : M ⟶ N) : augmented A B M ⟶ augmented A B N where
  f n := ModuleCat.ofHom (termMap A B f n)
  comm' i j h := by
    change i+1=j at h
    subst j
    rw [augmented_d, augmented_d]
    exact ModuleCat.hom_ext (δ_natural A B f i)

end
end GLCAmitsurAllDegrees

namespace GLCAmitsurAllDegrees
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits TensorProduct MonoidalCategory
open scoped TensorProduct
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (M : ModuleCat.{u} A)

/-- The actual tensor-extended augmented row in A-modules. -/
def extended := ((tensorLeft (ModuleCat.of A B)).mapHomologicalComplex
  (ComplexShape.up ℕ)).obj (augmented A B M)

theorem extended_d (n : ℕ) : (extended A B M).d n (n+1) =
    ModuleCat.ofHom ((δ A B M n).lTensor B) := by
  change (tensorLeft (ModuleCat.of A B)).map ((augmented A B M).d n (n+1)) = _
  rw [augmented_d]
  rfl

def contractComponent (i j : ℕ) : (extended A B M).X i ⟶ (extended A B M).X j :=
  if h : j+1=i then
    eqToHom (congrArg (extended A B M).X h.symm) ≫ ModuleCat.ofHom (s A B M j)
  else 0

@[simp] theorem contractComponent_read (n : ℕ) :
    contractComponent A B M (n+1) n = ModuleCat.ofHom (s A B M n) := by
  simp [contractComponent]

/-- A genuine Mathlib contracting homotopy of the entire augmented
row after applying the cover. This needs no flatness. -/
def contraction : Homotopy (𝟙 (extended A B M)) 0 where
  hom := contractComponent A B M
  zero i j h := by
    change ¬ j+1=i at h
    simp [contractComponent, h]
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.prevD_zero_cochainComplex, Homotopy.dNext_cochainComplex,
        contractComponent_read, extended_d]
      simp only [add_zero, HomologicalComplex.id_f, HomologicalComplex.zero_f]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (LinearMap.congr_fun (lower_contract A B M) x).symm
    | succ n =>
      rw [Homotopy.prevD_succ_cochainComplex, Homotopy.dNext_cochainComplex,
        contractComponent_read, contractComponent_read, extended_d, extended_d]
      simp only [add_zero, HomologicalComplex.id_f, HomologicalComplex.zero_f]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (LinearMap.congr_fun (upper_contract A B M n) x).symm

end
end GLCAmitsurAllDegrees

namespace GLCAmitsurAllDegrees
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
open CategoryTheory TensorProduct
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable {M N P : ModuleCat.{u} A}

theorem termMap_id (n : ℕ) : termMap A B (𝟙 M) n = LinearMap.id := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply TensorProduct.ext'
    intro b x
    change b ⊗ₜ[A] termMap A B (𝟙 M) n x = b ⊗ₜ[A] x
    rw [ih, LinearMap.id_apply]

theorem termMap_comp (f : M ⟶ N) (g : N ⟶ P) (n : ℕ) :
    termMap A B (f ≫ g) n = (termMap A B g n).comp (termMap A B f n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply TensorProduct.ext'
    intro b x
    change b ⊗ₜ[A] termMap A B (f ≫ g) n x =
      b ⊗ₜ[A] termMap A B g n (termMap A B f n x)
    rw [ih, LinearMap.comp_apply]

/-- The augmented row, including the original module in degree zero,
is functorial for every module morphism. -/
def rowFunctor : ModuleCat.{u} A ⥤ CochainComplex (ModuleCat.{u} A) ℕ where
  obj M := augmented A B M
  map f := rowMap A B f
  map_id M := by
    apply HomologicalComplex.hom_ext
    intro n
    exact ModuleCat.hom_ext (termMap_id A B n)
  map_comp f g := by
    apply HomologicalComplex.hom_ext
    intro n
    exact ModuleCat.hom_ext (termMap_comp A B f g n)

end
end GLCAmitsurAllDegrees
