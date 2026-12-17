import GLCProjectiveEffectiveSpace
import GLCAffineCartierFraction

/-! All opens of the dual-number chart are principal. Only the topology is reduced here. Denominators and numerators are taken in the thickened ring. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.KUniversal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective
variable (k : Type u) [Field k]
local notation "K" => DualNumber k
local notation "A" => DualNumber k[X]
local notation "B" => DualNumber (LaurentPolynomial k)
local notation "V" => Spec (CommRingCat.of A)
local notation "Z" => space k
local notation "M₀" => ModuleCat.of A A
local notation "M₁" => ModuleCat.of B B
local notation "j" i => Spec.map (CommRingCat.ofHom (Effective.res k i))
local notation "ι" i => chart k i

open TopologicalSpace

def reduce : A →+* k[X] := (TrivSqZeroExt.fstHom k[X] k[X] k[X]).toRingHom

theorem samePoint (p : PrimeSpectrum A) :
    PrimeSpectrum.comap (reduce k) (PrimeSpectrum.comap (algebraMap k[X] A) p) = p := by
  apply PrimeSpectrum.ext
  ext z
  change algebraMap k[X] A z.fst ∈ p.asIdeal ↔ z ∈ p.asIdeal
  have hn : tiny z.snd ∈ p.asIdeal :=
    or_self_iff.mp (p.isPrime.mem_or_mem (show tiny z.snd * tiny z.snd ∈ p.asIdeal by
      rw [tiny_mul]; exact p.asIdeal.zero_mem))
  have h : algebraMap k[X] A z.fst + tiny z.snd = z :=
    TrivSqZeroExt.ext (add_zero _) (zero_add _)
  exact ⟨fun t => h ▸ p.asIdeal.add_mem t hn, fun t => by
    have u := p.asIdeal.sub_mem t hn
    rwa [← show algebraMap k[X] A z.fst = z - tiny z.snd from eq_sub_of_add_eq h] at u⟩

theorem principal (U : (V).Opens) : ∃ f : A, U = PrimeSpectrum.basicOpen f := by
  let W := Opens.comap (PrimeSpectrum.comap (reduce k)) U
  obtain ⟨f,hf⟩ := GLCAffineCartier.Forms.principal (k := k) W
  refine ⟨algebraMap k[X] A f, ?_⟩
  change (U : Opens (PrimeSpectrum.Top A)) = _
  rw [← PrimeSpectrum.comap_basicOpen, ← hf]
  apply SetLike.ext
  intro p
  change p ∈ U ↔ PrimeSpectrum.comap (reduce k) (PrimeSpectrum.comap (algebraMap k[X] A) p) ∈ U
  rw [samePoint]

abbrev poly (U : (V).Opens) : A →+* Γ(V,U) := (StructureSheaf.toOpen A U).hom

theorem fraction (U : (V).Opens) (a : Γ(V,U)) :
    ∃ s b : A, IsUnit (poly k U s) ∧ a * poly k U s = poly k U b := by
  obtain ⟨f, rfl⟩ := principal k U
  obtain ⟨z,hz⟩ := StructureSheaf.toBasicOpen_surjective A f a
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj f z
  refine ⟨f ^ n, b, ?_, ?_⟩
  · rw [map_pow]
    exact (StructureSheaf.isUnit_to_basicOpen_self A f).pow _
  · rw [← map_pow] at hb
    have he := congrArg (StructureSheaf.toBasicOpen A f) hb
    rw [map_mul, hz] at he
    unfold poly
    rw [← StructureSheaf.localization_toBasicOpen]
    exact he

end
end GLC1.ProjectiveLine.KUniversal
