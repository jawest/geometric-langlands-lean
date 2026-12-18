import GLCProjectiveCubicExample
import GLCProjectiveKUnivFraction

/-! Every open in a cubic chart is principal. Reduction and its coefficient section induce inverse maps on points, including over nonreduced chart rings. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Cotangent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart Cubic
variable (k : Type u) [Field k]
local notation "R" => Base k
local notation "A" => (Base k)[X]
local notation "V" => Spec (CommRingCat.of A)

open TopologicalSpace

def project : A →+* k[X] := mapRingHom (Cubic.reduce k)
def split : k[X] →+* A := mapRingHom (algebraMap k R)

theorem split_id (c : R) : Cubic.reduce k (algebraMap k R (Cubic.reduce k c)) =
    Cubic.reduce k c := by
  change Cubic.reduce k (AdjoinRoot.of _ _) = _
  rw [Cubic.reduce,AdjoinRoot.lift_of,RingHom.id_apply]

theorem samePoint (p : PrimeSpectrum A) :
    PrimeSpectrum.comap (project k) (PrimeSpectrum.comap (split k) p) = p := by
  apply PrimeSpectrum.ext
  ext z
  change split k (project k z) ∈ p.asIdeal ↔ z ∈ p.asIdeal
  have hn : split k (project k z) - z ∈ p.asIdeal := by
    have h : IsNilpotent (split k (project k z) - z) := by
      refine NilGauge.chart_nil (NilGauge.small_chart ?_) (Cubic.nil k)
      intro n
      rw [← Cubic.kernel, RingHom.mem_ker, coeff_sub, map_sub]
      change Cubic.reduce k (((z.map (Cubic.reduce k)).map (algebraMap k R)).coeff n) - _ = _
      rw [coeff_map, coeff_map, split_id, sub_self]
    obtain ⟨n,e⟩ := h
    exact p.isPrime.mem_of_pow_mem n (e.symm ▸ p.asIdeal.zero_mem)
  exact ⟨fun h => by simpa only [sub_sub_cancel] using p.asIdeal.sub_mem h hn,
    fun h => by simpa only [sub_add_cancel] using p.asIdeal.add_mem hn h⟩

theorem principal (U : (V).Opens) : ∃ f : A, U = PrimeSpectrum.basicOpen f := by
  let W := Opens.comap (PrimeSpectrum.comap (project k)) U
  obtain ⟨f,hf⟩ := GLCAffineCartier.Forms.principal (k := k) W
  refine ⟨split k f, ?_⟩
  change (U : Opens (PrimeSpectrum.Top A)) = _
  rw [← PrimeSpectrum.comap_basicOpen, ← hf]
  apply SetLike.ext
  intro p
  change p ∈ U ↔ PrimeSpectrum.comap (project k) (PrimeSpectrum.comap (split k) p) ∈ U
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
end GLC1.ProjectiveLine.Cotangent
