import GLCJetProperMoment

/-! Density of the two actual opens on which the moment map is invertible. -/
namespace GLCJet.LineSlTwo.Gr.Moment.Incidence
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 2000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Puncture Puncture.Full GLC1.ProjectiveLine

theorem dense_principal {R : Type u} [CommRing R] [IsDomain R] (a : R) (ha : a ≠ 0) :
    Dense (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) := by
  apply (PrimeSpectrum.basicOpen a).isOpen.dense
  refine ⟨⟨⊥,Ideal.bot_prime⟩,?_⟩
  exact fun h => ha (Ideal.mem_bot.mp h)

variable (k : Type u) [Field k] [CharZero k]
local notation "S" => (MvPolynomial (Fin 3) k ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)

/-- The symbol injection into the first affine plane proves integrality of the cone ring. -/
theorem cone_domain : IsDomain S := by
  have hi : Function.Injective (north k) :=
    Subtype.val_injective.comp (coneRange k).injective
  exact Function.Injective.isDomain (north k) hi

theorem dense_puncture : Dense (awayVertex k).carrier := by
  letI := cone_domain k
  have he : eC k ≠ 0 := by
    intro h
    have eq := north_e k
    rw [h,map_zero] at eq
    exact Polynomial.X_ne_zero eq.symm
  exact (dense_principal _ he).mono fun _ hx => Or.inl hx

/-- On both planes the puncture pulls back to the nonzero fiber coordinate. -/
theorem dense_inverse_image : Dense ((moment k) ⁻¹ᵁ (awayVertex k)).carrier := by
  intro z
  obtain ⟨b,q,rfl⟩ := Full.covers k z
  have h : Set.MapsTo (leg k b).base (PrimeSpectrum.basicOpen (t k) : Set (PrimeSpectrum T))
      ((moment k) ⁻¹ᵁ (awayVertex k)).carrier := by
    intro y hy
    change ((leg k b ≫ moment k).base y) ∈ (awayVertex k).carrier
    rw [on_chart]
    have e := (open_base (puncture_chart k b)).2 y
    rw [basic_range, Scheme.Opens.range_ι] at e
    exact e.mp hy
  exact h.closure (leg k b).base.hom.continuous (dense_principal (t k) Polynomial.X_ne_zero q)

end
end GLCJet.LineSlTwo.Gr.Moment.Incidence
