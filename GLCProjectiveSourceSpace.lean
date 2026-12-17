import GLCProjectiveCartierFreeCover
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph

/-! The coefficient-preserving power map is a homeomorphism on underlying spaces, even for imperfect fields. Only the chart calculation uses p-th powers of coefficients. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Original
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open AlgebraicGeometry TwoChart Polynomial
variable (k : Type u) [Field k] (p : ℕ) [NeZero p] [CharP k p]
local notation "Z" => model k
local notation "P" => Global.power k p
local notation "A" => Spec (CommRingCat.of k[X])
local notation "a₀" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (expand k p)))
local notation "ι" i => chartMap k i

theorem affine_homeo : IsHomeomorph (a₀).base := by
  letI := CharP.char_is_prime_of_pos k p
  refine PrimeSpectrum.isHomeomorph_comap (expand k p).toRingHom ?_ ?_
  · intro q
    refine ⟨p, NeZero.pos p, q.map (frobenius k p), ?_⟩
    change expand k p _ = q ^ p
    rw [← map_expand, expand_char]
  · rw [(RingHom.injective_iff_ker_eq_bot (expand k p).toRingHom).mp (expand_injective (NeZero.pos p))]
    exact bot_le

omit [NeZero p] [CharP k p] in
theorem power_eq (i : Side.{u}) (x : A) :
    (P).base ((ι i).base x) = (ι i).base ((a₀).base x) :=
  congrArg (fun f : A ⟶ Z => f.base x) (Global.chart_power k p i)

theorem homeo : IsHomeomorph (P).base := by
  have h := affine_homeo k p
  refine ⟨(P).base.hom.continuous, ?_, ?_, ?_⟩
  · intro U hU
    apply isOpen_iff_forall_mem_open.mpr
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, t, rfl⟩ := chartMap_cover k x
    refine ⟨(ι i).base '' ((a₀).base '' ((ι i).base ⁻¹' U)), ?_,
      (ι i).isOpenEmbedding.isOpenMap _ (h.isOpenMap _ (hU.preimage (ι i).base.hom.continuous)),
      _, ⟨t, hx, rfl⟩, (power_eq k p i t).symm⟩
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, hy, power_eq k p i y⟩
  · intro x y he
    obtain ⟨i, s, rfl⟩ := chartMap_cover k x
    have hy : y ∈ (ι i).opensRange := by
      rw [← PowerCover.chart_preimage k p i]
      exact ⟨_, (power_eq k p i s).symm.trans he⟩
    obtain ⟨t, rfl⟩ := hy
    rw [power_eq, power_eq] at he
    exact congrArg (ι i).base (h.bijective.1 ((ι i).isOpenEmbedding.injective he))
  · intro x
    obtain ⟨i, s, rfl⟩ := chartMap_cover k x
    obtain ⟨t, rfl⟩ := h.bijective.2 s
    exact ⟨_, power_eq k p i t⟩

end
end GLC1.ProjectiveLine.Cartier.Original
