import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace GLCJet.EtaleAugmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 200000

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

def quotientReduction (I : Ideal A) (n : ℕ) : (A ⧸ I^(n+1)) →ₐ[R] (A ⧸ I) where
  __ := Ideal.Quotient.factor (show I^(n+1) ≤ I by
    simpa only [pow_one] using Ideal.pow_le_pow_right (I := I) (show 1 ≤ n+1 by omega))
  commutes' r := by
    change Ideal.Quotient.factor _ (Ideal.Quotient.mk _ (algebraMap R A r)) =
      Ideal.Quotient.mk _ (algebraMap R A r)
    rfl

theorem quotientReduction_mk (I : Ideal A) (n : ℕ) (a : A) :
    quotientReduction (R := R) I n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a := rfl

theorem quotientReduction_surj (I : Ideal A) (n : ℕ) :
    Function.Surjective (quotientReduction (R := R) I n) :=
  Ideal.Quotient.factor_surjective (show I^(n+1) ≤ I by
    simpa only [pow_one] using Ideal.pow_le_pow_right (I := I) (show 1 ≤ n+1 by omega))

theorem quotientReduction_ker (I : Ideal A) (n : ℕ) :
    RingHom.ker (quotientReduction (R := R) I n).toRingHom =
      I.map (Ideal.Quotient.mk (I^(n+1))) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply Ideal.mem_map_of_mem
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change quotientReduction (R := R) I n (Ideal.Quotient.mk _ a) = 0 at hx
    rwa [quotientReduction_mk] at hx
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change quotientReduction (R := R) I n (Ideal.Quotient.mk _ a) = 0
    rw [quotientReduction_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha

theorem quotientReduction_ker_pow (I : Ideal A) (n : ℕ) :
    RingHom.ker (quotientReduction (R := R) I n).toRingHom ^ (n+1) = ⊥ := by
  rw [quotientReduction_ker, ← Ideal.map_pow]
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change Ideal.Quotient.mk (I^(n+1)) a ∈ (⊥ : Ideal (A ⧸ I^(n+1)))
    exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  · exact bot_le

omit [Algebra R A] in
theorem unique_of_surjective_nilpotent
    {S C : Type u} [CommRing S] [Algebra R S] [Algebra.FormallyEtale R S]
    [CommRing C] [Algebra R C] [Algebra R A]
    (g : A →ₐ[R] C) (hg : Function.Surjective g) (hK : IsNilpotent (RingHom.ker g.toRingHom)) :
    Function.Bijective (g.comp : (S →ₐ[R] A) → (S →ₐ[R] C)) := by
  constructor
  · intro f k h
    exact Algebra.FormallyUnramified.lift_unique' g hK f k h
  · intro f
    exact ⟨Algebra.FormallySmooth.liftOfSurjective f g hg hK,
      Algebra.FormallySmooth.comp_liftOfSurjective f g hg hK⟩

end
end GLCJet.EtaleAugmentation
