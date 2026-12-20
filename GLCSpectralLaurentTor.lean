import GLCSpectralLaurentUnit
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Monoidal.Tor

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct
namespace GLCSpectral.LaurentUnit
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

open scoped ZeroObject
namespace Derived

section Resolution
variable (D : R →ₗ[R] R) (q : R →ₗ[R] M)

/-- Homological grading, so the odd basis is in degree one. -/
def terms (R : Type u) [CommRing R] : ℕ → ModuleCat.{u} R
  | 0 | 1 => ModuleCat.of R R
  | _ + 2 => 0

def arrow : ∀ n : ℕ, terms R (n+1) ⟶ terms R n
  | 0 => ModuleCat.ofHom D
  | _ + 1 => 0

def two : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (terms R) (arrow D) fun _ => zero_comp

theorem first : (two D).d 1 0 = ModuleCat.ofHom D :=
  ChainComplex.of_d _ _ _ 0

theorem higher (n : ℕ) : (two D).d (n+2) (n+1) = 0 :=
  ChainComplex.of_d _ _ _ (n+1)

theorem acyclic_pos (h : Function.Injective D) (n : ℕ) : (two D).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp)]
  cases n with
  | zero =>
    apply (ShortComplex.exact_iff_mono _ (higher D 0)).mpr
    change Mono ((two D).d 1 0)
    rw [first]
    exact (ModuleCat.mono_iff_injective _).mpr h
  | succ n =>
    exact ShortComplex.exact_of_isZero_X₂ _ (isZero_zero _)

def free (h : Function.Injective D) (e : Function.Exact D q) (s : Function.Surjective q) :
    ProjectiveResolution (ModuleCat.of R M) where
  complex := two D
  projective := by
    have a : Projective (ModuleCat.of R R) := IsProjective.iff_projective.mp inferInstance
    rintro (_|_|n)
    · exact a
    · exact a
    · exact (isZero_zero _).projective
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨ModuleCat.ofHom q, by
    rw [first]
    apply ModuleCat.hom_ext
    exact LinearMap.ext e.apply_apply_eq_zero⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
      · refine ⟨?_, (ModuleCat.epi_iff_surjective _).mpr s⟩
        apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
        change Function.Exact ((two D).d 1 0).hom q
        rw [first]
        exact e
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · exact acyclic_pos D h n
      · apply ChainComplex.exactAt_succ_single_obj⟩

end Resolution

abbrev tensorBy (M : Type u) [AddCommGroup M] [Module R M] :=
  (tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R M)

/-- Only the differential out of degree one needs checking. -/
def H₁ (D : R →ₗ[R] R) (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive]
    (h : F.map (ModuleCat.ofHom D) = 0) :
    ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (two D)).homology 1 ≅
    F.obj (ModuleCat.of R R) := by
  let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (two D)
  have hf : K.d 2 1 = 0 := by
    rw [show K.d 2 1 = F.map ((two D).d 2 1) from rfl, higher D 0, F.map_zero]
  have hg : K.d 1 0 = 0 := by
    rw [show K.d 1 0 = F.map ((two D).d 1 0) from rfl, first,h]
  exact (K.homologyIsoSc' 2 1 0 (by simp) (by simp)) ≪≫
    (ShortComplex.LeftHomologyData.ofZeros (K.sc' 2 1 0) hf hg).homologyIso

variable (k : Type u) [Field k]
local notation "A" => LaurentPolynomial k
attribute [local instance 5] residue
attribute [local instance high] Semiring.toModule
set_option synthInstance.maxHeartbeats 120000

/-- The resolution of evaluation at the unit in the abelian category of A-modules. -/
def atUnit : ProjectiveResolution (ModuleCat.of A k) :=
  free (boundary k) (Algebra.linearMap A k) (regular k) (resolution k).2.2.1
    (resolution k).2.2.2

local notation "F" => tensorBy (R := A) k

/-- A comparison in the homotopy category for the pinned left-derived tensor functor. -/
def comparison :
    (F).leftDerivedToHomotopyCategory.obj (ModuleCat.of A k) ≅
      ((F).mapHomologicalComplex (ComplexShape.down ℕ) ⋙ HomotopyCategory.quotient _ _).obj
        (two (boundary k)) :=
  (atUnit k).isoLeftDerivedToHomotopyCategoryObj F

theorem tensor_zero :
    (F).map (ModuleCat.ofHom (boundary k)) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact LinearMap.congr_fun (arrow_zero k) x

/-- The odd term computes actual Tor₁, as an A-module via evaluation. -/
def torOne :
    ((Tor (ModuleCat.{u} A) 1).obj (ModuleCat.of A k)).obj (ModuleCat.of A k) ≅
      ModuleCat.of A k :=
  (atUnit k).isoLeftDerivedObj F 1 ≪≫ H₁ (boundary k) F (tensor_zero k) ≪≫
    ρ_ (ModuleCat.of A k)

end Derived
end
end GLCSpectral.LaurentUnit
