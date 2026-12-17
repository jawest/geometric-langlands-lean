import GLCProjectiveCartierDirect
import Mathlib.RingTheory.Localization.Ideal

/-! Clear denominators on principal opens. This suffices on both the
polynomial and Laurent charts since their coordinate rings are PIDs. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCAffineTildeHomUnique GLCAffineTildeLocalQuotient GLCSchemeModulePullback
open GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cartier.Direct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open Polynomial
variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
local notation "A" => Spec (CommRingCat.of R)
local notation "B" => Spec (CommRingCat.of S)
local notation "F" => Spec.map (CommRingCat.ofHom φ)


theorem principal [IsPrincipalIdealRing R] (U : (A).Opens) :
    ∃ f : R, U = PrimeSpectrum.basicOpen f := by
  let V : Opens (PrimeSpectrum.Top R) := U
  obtain ⟨I, h⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp V.isOpen.isClosed_compl
  refine ⟨Submodule.IsPrincipal.generator I, ?_⟩
  change V = _
  apply SetLike.coe_injective
  rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl, ← PrimeSpectrum.zeroLocus_span,
    show Ideal.span {Submodule.IsPrincipal.generator I} = I from
      Submodule.IsPrincipal.span_singleton_generator I, ← h, compl_compl]

theorem laurent_principal (k : Type u) [Field k] : IsPrincipalIdealRing (LaurentPolynomial k) where
  principal I := by
    rw [← IsLocalization.map_comap (Submonoid.powers (X : k[X])) (LaurentPolynomial k) I]
    exact Submodule.IsPrincipal.map_ringHom _ (by infer_instance)

abbrev functions (U : (B).Opens) := (Spec.structureSheaf S).val.obj (op U)

theorem cleared (U : (B).Opens) (f : S) (hf : U = PrimeSpectrum.basicOpen f)
    (x : functions U) : ∃ (n : ℕ) (b : S),
    StructureSheaf.toOpen S U (f ^ n) * x = StructureSheaf.toOpen S U b := by
  subst U
  obtain ⟨z, hz⟩ := StructureSheaf.toBasicOpen_surjective S f x
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj f z
  refine ⟨n, b, ?_⟩
  rw [← map_pow] at hb
  have e := congrArg (StructureSheaf.toBasicOpen S f) hb
  rw [map_mul, hz, mul_comm] at e
  change (StructureSheaf.toOpen S (PrimeSpectrum.basicOpen f)).hom (f ^ n) * x =
    (StructureSheaf.toOpen S (PrimeSpectrum.basicOpen f)).hom b
  rw [← StructureSheaf.localization_toBasicOpen]
  exact e

theorem killed (U : (B).Opens) (f : S) (hf : U = PrimeSpectrum.basicOpen f)
    (m : S) (h : StructureSheaf.toOpen S U m = 0) : ∃ n : ℕ, f ^ n * m = 0 := by
  subst U
  have a : algebraMap S (Localization.Away f) m = 0 := by
    apply StructureSheaf.toBasicOpen_injective S f
    rw [map_zero]
    change (StructureSheaf.toOpen S (PrimeSpectrum.basicOpen f)).hom m = 0 at h
    rw [← StructureSheaf.localization_toBasicOpen] at h
    exact h
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f)
    (Localization.Away f) m).mp a
  exact ⟨n, hn⟩

theorem num_scale (U : (A).Opens) (r : R) (m : S) :
    StructureSheaf.toOpen R U r • (show Sec (tilde (restricted φ)) U from
      numerator (restricted φ) U m) = numerator (restricted φ) U (φ r * m) := by
  apply Subtype.ext
  funext x
  change algebraMap R (Localization.AtPrime x.1.asIdeal) r •
    LocalizedModule.mkLinearMap x.1.asIdeal.primeCompl (restricted φ) m =
    LocalizedModule.mkLinearMap x.1.asIdeal.primeCompl (restricted φ) (φ r * m)
  rw [algebraMap_smul, ← map_smul]
  rfl

theorem vanish [IsPrincipalIdealRing R] (U : (A).Opens) (m : S)
    (h : StructureSheaf.toOpen S (F ⁻¹ᵁ U) m = 0) : numerator (restricted φ) U m = 0 := by
  obtain ⟨f, rfl⟩ := principal U
  obtain ⟨n, hn⟩ := killed _ _ (basic φ f) m h
  have hu : IsUnit (StructureSheaf.toOpen R (PrimeSpectrum.basicOpen f) (f ^ n)) := by
    rw [map_pow]
    exact (StructureSheaf.isUnit_to_basicOpen_self R f).pow _
  apply hu.smul_left_cancel.mp
  rw [smul_zero, num_scale φ, map_pow, hn]
  exact map_zero (Tilde.toOpen (restricted φ) _).hom

theorem scale [IsPrincipalIdealRing R] (U : (A).Opens) (x : Sec (target φ) U) :
    ∃ (r : R) (m : S), IsUnit (StructureSheaf.toOpen R U r) ∧
      StructureSheaf.toOpen R U r • x = StructureSheaf.toOpen S (F ⁻¹ᵁ U) m := by
  obtain ⟨f, rfl⟩ := principal U
  obtain ⟨n, b, e⟩ := cleared _ _ (basic φ f) x
  refine ⟨f ^ n, b, ?_, ?_⟩
  · rw [map_pow]
    exact (StructureSheaf.isUnit_to_basicOpen_self R f).pow _
  · have h := pull_const φ (PrimeSpectrum.basicOpen f) (f ^ n)
    rw [map_pow φ] at h
    exact (congrArg (fun t : functions (F ⁻¹ᵁ PrimeSpectrum.basicOpen f) => t *
      (show functions (F ⁻¹ᵁ PrimeSpectrum.basicOpen f) from x)) h).trans e

end
end GLC1.ProjectiveLine.Cartier.Direct
