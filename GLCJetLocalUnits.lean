import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Nilpotent.Basic

open Algebra TensorProduct KaehlerDifferential
namespace GLCJet.LocalUnits
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

variable {T : Type v} [CommRing T] (I : Ideal T) (n : ℕ)

/-- In every target of the order-n quotient, the image of each member of
the diagonal ideal is nilpotent. -/
theorem difference_nilpotent {R : Type w} [CommRing R] (f : T ⧸ I^(n+1) →+* R)
    {x y : T} (h : y - x ∈ I) :
    IsNilpotent (f (Ideal.Quotient.mk _ y) - f (Ideal.Quotient.mk _ x)) := by
  refine ⟨n+1, ?_⟩
  rw [← map_sub, ← map_sub, ← map_pow, ← map_pow]
  have hx : (y-x)^(n+1) ∈ I^(n+1) := Ideal.pow_mem_pow h _
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

/-- Inverting one endpoint automatically inverts any other endpoint
congruent to it modulo the diagonal ideal. -/
theorem isUnit_other_endpoint {R : Type w} [CommRing R] (f : T ⧸ I^(n+1) →+* R)
    {x y : T} (h : y - x ∈ I)
    (hx : IsUnit (f (Ideal.Quotient.mk _ x))) : IsUnit (f (Ideal.Quotient.mk _ y)) := by
  have hn := difference_nilpotent I n f h
  have hu := hn.isUnit_add_right_of_commute hx (Commute.all _ _)
  simpa [sub_add_cancel] using hu

variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]

theorem two_endpoint_units {R : Type w} [CommRing R]
    (f : (A ⊗[k] A) ⧸ (KaehlerDifferential.ideal k A)^(n+1) →+* R) (s : A)
    (hs : IsUnit (f (Ideal.Quotient.mk _ (s ⊗ₜ[k] (1 : A))))) :
    IsUnit (f (Ideal.Quotient.mk _ ((1 : A) ⊗ₜ[k] s))) := by
  apply isUnit_other_endpoint (KaehlerDifferential.ideal k A) n f _ hs
  change Algebra.TensorProduct.lmul' (S := A) k ((1 : A) ⊗ₜ[k] s - s ⊗ₜ[k] (1 : A)) = 0
  simp

end
end GLCJet.LocalUnits
