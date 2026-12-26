import GLCJetSkyLine
import Mathlib.AlgebraicGeometry.Properties
namespace GLCJet.Sky
open DualNumber GLCJet.Incidence GLCJet.Upper
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800
variable (k : Type u) [Field k]
local notation "D" => k[ε]
local notation "P" => Polynomial k
local notation "sp" A:max => Spec (CommRingCat.of A)
local notation "Q" => patchRing k
attribute [local instance 2000] CommRing.toRing Ring.toSemiring
open GLC1.ProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
set_option synthInstance.maxHeartbeats 120000
variable [CharZero k]
local notation "F" => ambient k
local notation "B" => Standard.ProjLine k

omit [CharZero k] in
theorem line_reduced : AlgebraicGeometry.IsReduced (Standard.ProjLine k) := by
  apply (config := { allowSynthFailures := true }) isReduced_of_isReduced_stalk
  intro z
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show z ∈ ⨆ i, Standard.patch k i from by rw [Standard.covers]; exact Set.mem_univ z)
  rw [← Standard.image] at hi
  obtain ⟨w,rfl⟩ := hi
  haveI := Standard.inclusion_open k i
  let e := asIso ((Standard.inclusion k i).stalkMap w)
  exact isReduced_of_injective e.hom.hom e.commRingCatIsoToRingEquiv.injective

omit [CharZero k] in
theorem same_prime (w : PrimeSpectrum Q) : (dropX k ≫ thin k).base w = w := by
  apply PrimeSpectrum.ext
  rw [dropX,thin,← Spec.map_comp,← CommRingCat.ofHom_comp]
  ext x
  change keep k (red k x) ∈ w.asIdeal ↔ x ∈ w.asIdeal
  have hx : keep k (red k x) - x ∈ w.asIdeal := by
    apply nilradical_le_prime
    rw [mem_nilradical,nilpotent_iff,← red_kernel,RingHom.mem_ker,map_sub]
    have h : red k (keep k (red k x)) = red k x :=
      DFunLike.congr_fun (red_keep k) (red k x)
    rw [h,sub_self]
  exact ⟨fun h => by simpa only [sub_sub_cancel] using w.asIdeal.sub_mem h hx,
    fun h => by simpa only [sub_add_cancel] using w.asIdeal.add_mem hx h⟩

theorem onto : Function.Surjective (reduced k).base := by
  intro z
  obtain ⟨b,hb⟩ := covers k ((pullback.fst (moment k) (Infiber.upperMap k)).base z)
  cases b
  · obtain ⟨w,rfl⟩ := ((open_base (nx_open k)).2 z).mpr hb
    refine ⟨(projLeg k false).base ((dropX k).base w),?_⟩
    change (projLeg k false ≫ reduced k).base ((dropX k).base w) = _
    rw [reduced_north]
    exact congrArg (nx k).base (same_prime k w)
  · obtain ⟨w,rfl⟩ := ((open_base (sy_open k)).2 z).mpr hb
    refine ⟨(projLeg k true).base w,?_⟩
    change (projLeg k true ≫ reduced k).base w = _
    rw [reduced_south]

/-- In Mathlib's actual ideal-sheaf lattice, the marked copy of Proj has nilradical kernel. -/
theorem reduction_kernel : (reduced k).ker = (ambient k).nilradical := by
  apply le_antisymm
  · rw [← Scheme.IdealSheafData.radical_bot,← Scheme.IdealSheafData.vanishingIdeal_support]
    apply Scheme.IdealSheafData.subset_support_iff_le_vanishingIdeal.mp
    intro z _
    exact (reduced k).range_subset_ker_support (onto k z)
  · haveI := line_reduced k
    apply Scheme.IdealSheafData.le_ofIdeals_iff.mpr
    intro U s hs
    rw [affine,mem_nilradical] at hs
    exact RingHom.mem_ker.mpr (hs.map ((reduced k).app U.1).hom).eq_zero

end
end GLCJet.Sky
