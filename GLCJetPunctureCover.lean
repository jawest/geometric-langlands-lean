import GLCJetMomentVertex
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! The actual principal opens covering the complement of the vertex. -/
namespace GLCJet.LineSlTwo.Gr.Moment.Puncture
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 2400
variable (k : Type u) [Field k] [CharZero k]
local notation "R" => MvPolynomial (Fin 3) k
local notation "S" => (R ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
local notation "A" => Localization.Away (eC k * fC k)
local notation "B" => Localization.Away (x k * t k)
local notation "a₀" => algebraMap S A
local notation "b₀" => algebraMap T B
open IsLocalization
variable (b : Bool)
local notation "U" => Localization.Away (pivot k b)
local notation "V" => Localization.Away (t k)
local notation "i" => algebraMap S U
local notation "j" => algebraMap T V
open PrimeSpectrum

omit [CharZero k] in
theorem punctured :
    (zeroLocus (vertex k : Set S))ᶜ =
      (basicOpen (eC k) : Set (PrimeSpectrum S)) ∪ basicOpen (fC k) := by
  ext p
  exact off_vertex k p.asIdeal p.isPrime

omit [CharZero k] in
theorem intersection :
    basicOpen (eC k) ⊓ basicOpen (fC k) = basicOpen (eC k * fC k) :=
  (basicOpen_mul _ _).symm

theorem preimage :
    TopologicalSpace.Opens.comap (comap (chart k b).toRingHom) (basicOpen (eC k * fC k)) =
      basicOpen (x k * t k) := by
  rw [comap_basicOpen,basicOpen_mul (x k) (t k)]
  have h := opposite_open k b
  ext p
  change (chart k b (eC k * fC k)) ∉ p.asIdeal ↔ x k ∉ p.asIdeal ∧ t k ∉ p.asIdeal
  have ho := h p.asIdeal p.isPrime
  have hp := primary k b
  rw [map_mul,p.isPrime.mul_mem_iff_mem_or_mem,not_or]
  cases b
  · change chart k false (eC k) = t k at hp
    change chart k false (fC k) ∉ p.asIdeal ↔ _ at ho
    rw [hp,ho]
    tauto
  · change chart k true (fC k) = t k at hp
    change chart k true (eC k) ∉ p.asIdeal ↔ _ at ho
    rw [hp,ho]
    tauto

end
end GLCJet.LineSlTwo.Gr.Moment.Puncture
