import GLCSpectralLaurentTor
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Coefficients in the Laurent augmentation resolution

Apply the unit resolution in the resolved (second) slot of Mathlib's Tor.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open LaurentPolynomial
open scoped ZeroObject TensorProduct

namespace GLCSpectral.LaurentUnit.Derived.Coeff
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

variable (k : Type u) [Field k]
local notation "A" => LaurentPolynomial k
attribute [local instance 5] residue
attribute [local instance high] Semiring.toModule
set_option synthInstance.maxHeartbeats 120000

variable (M : ModuleCat.{u} (LaurentPolynomial k))
abbrev coeffTensor : ModuleCat.{u} A ⥤ ModuleCat.{u} A :=
  (tensoringLeft (ModuleCat.{u} A)).obj M

local notation "F" => (coeffTensor k M)

/-- Multiplication by the unit-augmentation equation on the coefficient module. -/
def difference : M ⟶ M :=
  ModuleCat.ofHom
    { toFun := fun m : M => (T 1 - 1 : A) • m
      map_add' := fun x y => smul_add _ x y
      map_smul' := fun c m => by
        simp only [RingHom.id_apply, smul_smul]
        rw [mul_comm] }

/-- Conjugating the tensored resolution's boundary by the right unitor gives
multiplication by the augmentation equation, not the zero map in general. -/
theorem boundary_square :
    (F).map (ModuleCat.ofHom (boundary k)) ≫ (ρ_ M).hom =
      (ρ_ M).hom ≫ difference k M := by
  apply (cancel_epi (ρ_ M).inv).mp
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  change ((ρ_ M).inv ≫ (F).map (ModuleCat.ofHom (boundary k)) ≫ (ρ_ M).hom) m =
    ((ρ_ M).inv ≫ (ρ_ M).hom ≫ difference k M) m
  rw [Iso.inv_hom_id_assoc]
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.rightUnitor_inv_apply]
  change (ρ_ M).hom ((M ◁ ModuleCat.ofHom (boundary k)) (m ⊗ₜ[A] (1 : A))) =
    (T 1 - 1 : A) • m
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply, ModuleCat.MonoidalCategory.rightUnitor_hom_apply]
  simp [boundary, LinearMap.mulLeft_apply]

abbrev coeffComplex : ChainComplex (ModuleCat.{u} A) ℕ :=
  ((F).mapHomologicalComplex (ComplexShape.down ℕ)).obj (two (boundary k))

local notation "Q" => (coeffComplex k M)

/-- Mathlib's Tor₁ with arbitrary left coefficient module computes the invariants
of the Laurent action; only the unit in the second slot is resolved. -/
def torOne : ((Tor (ModuleCat.{u} A) 1).obj M).obj (ModuleCat.of A k) ≅
    kernel (difference k M) := by
  have hf : (Q).d 2 1 = 0 := by
    rw [show (Q).d 2 1 = (F).map ((two (boundary k)).d 2 1) from rfl,
      higher (boundary k) 0, (F).map_zero]
  let S := (Q).sc' 2 1 0
  have hS : S.f = 0 := hf
  have hg : S.g = (F).map (ModuleCat.ofHom (boundary k)) := by
    change (F).map ((two (boundary k)).d 1 0) = _
    rw [first]
  exact (atUnit k).isoLeftDerivedObj F 1 ≪≫
    (Q).homologyIsoSc' 2 1 0 (by simp) (by simp) ≪≫
      (ShortComplex.LeftHomologyData.ofHasKernel S hS).homologyIso ≪≫
      kernelIsoOfEq hg ≪≫
      kernel.mapIso _ _ (ρ_ M) (ρ_ M) (boundary_square k M)

/-- Degree zero is the coinvariants of the Laurent action. -/
def torZero : ((Tor (ModuleCat.{u} A) 0).obj M).obj (ModuleCat.of A k) ≅
    cokernel (difference k M) := by
  let S := (Q).sc' 1 0 0
  have hg : S.g = 0 := by
    change (Q).d 0 0 = 0
    exact (Q).shape 0 0 (by simp)
  have hf : S.f = (F).map (ModuleCat.ofHom (boundary k)) := by
    change (F).map ((two (boundary k)).d 1 0) = _
    rw [first]
  exact (atUnit k).isoLeftDerivedObj F 0 ≪≫
    (Q).homologyIsoSc' 1 0 0 (by simp) (by simp) ≪≫
      (ShortComplex.LeftHomologyData.ofHasCokernel S hg).homologyIso ≪≫
      cokernelIsoOfEq hf ≪≫
      cokernel.mapIso _ _ (ρ_ M) (ρ_ M) (boundary_square k M)

/-- Higher Tor vanishes because the resolved second input has length one. -/
theorem torHigher (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} A) (n + 2)).obj M).obj (ModuleCat.of A k)) := by
  have hz : IsZero ((Q).X (n + 2)) := by
    change IsZero ((F).obj (0 : ModuleCat.{u} A))
    exact (F).map_isZero (isZero_zero _)
  have he : (Q).ExactAt (n + 2) := by
    rw [HomologicalComplex.exactAt_iff]
    exact ShortComplex.exact_of_isZero_X₂ _ hz
  exact he.isZero_homology.of_iso ((atUnit k).isoLeftDerivedObj F (n + 2))

open DualNumber

/-- The nontrivial unipotent test has Laurent generator acting by `1+ε`. -/
def jordanUnit : (DualNumber k)ˣ where
  val := 1 + ε
  inv := 1 - ε
  val_inv := by rw [add_mul, one_mul, mul_sub, mul_one, eps_mul_eps, sub_zero, sub_add_cancel]
  inv_val := by rw [sub_mul, one_mul, mul_add, mul_one, eps_mul_eps, add_zero, add_sub_cancel_right]

def jordanEval : A →+* DualNumber k :=
  eval₂ (algebraMap k (DualNumber k)) (jordanUnit k)

def jordan : ModuleCat.{u} A :=
  (ModuleCat.restrictScalars (jordanEval k)).obj (ModuleCat.of (DualNumber k) (DualNumber k))

theorem jordan_delta : jordanEval k (T 1 - 1) = (ε : DualNumber k) := by
  simp [jordanEval, eval₂_T, jordanUnit]

theorem jordan_apply (x : DualNumber k) :
    (difference k (jordan k)) x = ((ε : DualNumber k) * x : DualNumber k) := by
  change jordanEval k (T 1 - 1) * x = _
  rw [jordan_delta]

/-- The invariant generator is nonzero, but becomes zero in the cokernel. -/
theorem jordan_control :
    (ε : DualNumber ℚ) ≠ 0 ∧
    (difference ℚ (jordan ℚ)) (1 : DualNumber ℚ) = (ε : DualNumber ℚ) ∧
    (difference ℚ (jordan ℚ)) (ε : DualNumber ℚ) = 0 ∧
    (cokernel.π (difference ℚ (jordan ℚ))) (ε : DualNumber ℚ) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h' := congrArg (fun a : DualNumber ℚ => a.snd) h
    norm_num at h'
  · rw [jordan_apply, mul_one]
  · rw [jordan_apply, eps_mul_eps]
  · have h := cokernel.condition (difference ℚ (jordan ℚ))
    have e : (difference ℚ (jordan ℚ)) (1 : DualNumber ℚ) = (ε : DualNumber ℚ) := by
      rw [jordan_apply, mul_one]
    have h' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : DualNumber ℚ)
    change (cokernel.π (difference ℚ (jordan ℚ)))
      ((difference ℚ (jordan ℚ)) (1 : DualNumber ℚ)) = 0 at h'
    rwa [e] at h'

end
end GLCSpectral.LaurentUnit.Derived.Coeff
