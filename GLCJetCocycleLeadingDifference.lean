import GLCJetLeadingMiddleFace

open MvPolynomial GLCJet.TripleCoordinates
namespace GLCJet.CoefficientJet
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 512

variable (k : Type u) [CommRing k] (σ : Type v)

local notation "P" => MvPolynomial σ (A k σ)
local notation "I" => varsIdeal (A k σ) σ
local notation "J" => varsIdeal (A k σ) (σ ⊕ σ)

theorem face_preserves_pow (i j : Fin 3) (n : ℕ)
    (hX : ∀ z : σ, coordinateFace k σ i j (X z) ∈ J) (p : P) (hp : p ∈ I ^ n) :
    coordinateFace k σ i j p ∈ J ^ n := by
  let f := (coordinateFace k σ i j).toRingHom
  have hm : Ideal.map f I ≤ J := by
    apply Ideal.map_le_iff_le_comap.mpr
    rw [varsIdeal, Ideal.span_le]
    rintro _ ⟨z, rfl⟩
    exact hX z
  have h := Ideal.mem_map_of_mem f hp
  rw [Ideal.map_pow] at h
  exact (Ideal.pow_right_mono hm n) h

theorem face01_preserves_pow (n : ℕ) (p : P) (hp : p ∈ I ^ n) :
    coordinateFace k σ 0 1 p ∈ J ^ n :=
  face_preserves_pow k σ 0 1 n
    (fun i => by rw [face01_X]; exact Ideal.subset_span (Set.mem_range_self _)) p hp

theorem face12_preserves_pow (n : ℕ) (p : P) (hp : p ∈ I ^ n) :
    coordinateFace k σ 1 2 p ∈ J ^ n :=
  face_preserves_pow k σ 1 2 n
    (fun i => by rw [face12_X]; exact Ideal.subset_span (Set.mem_range_self _)) p hp

theorem face02_preserves_pow (n : ℕ) (p : P) (hp : p ∈ I ^ n) :
    coordinateFace k σ 0 2 p ∈ J ^ n :=
  face_preserves_pow k σ 0 2 n
    (fun i => by
      rw [face02_X]
      exact Ideal.add_mem _ (Ideal.subset_span (Set.mem_range_self _))
        (Ideal.subset_span (Set.mem_range_self _))) p hp

open Classical in
theorem homogeneous_mod_high (n : ℕ) (p : P) (hp : p ∈ I ^ n) :
    p - homogeneousComponent n p ∈ I ^ (n+1) := by
  rw [varsIdeal_power_eq_depth] at hp ⊢
  intro β hb
  rw [coeff_sub, coeff_homogeneousComponent]
  by_cases e : β.degree = n
  · rw [if_pos e, sub_self]
  · rw [if_neg e, sub_zero]
    apply hp β
    omega

/-- The scalar cocycle in successive difference coordinates, with the
actual middle-point coefficient action in the 12 face. -/
def finiteCocycle (n : ℕ) (p : P) : Prop :=
  Ideal.Quotient.mk (J ^ (n+1)) (coordinateFace k σ 0 2 p) =
    Ideal.Quotient.mk _ (coordinateFace k σ 1 2 p * coordinateFace k σ 0 1 p)

open Classical in
/-- A normalized scalar finite cocycle has at most one lift by one
order above the first jet, with respect to the actual three faces. -/
theorem normalized_cocycle_next_unique [Algebra ℚ k] (n : ℕ) (hn : 1 < n)
    (p q : P) (hp : finiteCocycle k σ n p) (hq : finiteCocycle k σ n q)
    (hp0 : p - 1 ∈ I) (hq0 : q - 1 ∈ I)
    (he : p - q ∈ I ^ n) :
    p - q ∈ I ^ (n+1) := by
  let δ := p-q
  let d := homogeneousComponent n δ
  let π : D k σ →+* D k σ ⧸ J ^ (n+1) := Ideal.Quotient.mk _
  have e : δ - d ∈ I ^ (n+1) := homogeneous_mod_high k σ n δ he
  have e01 : π (coordinateFace k σ 0 1 δ) = π (coordinateFace k σ 0 1 d) := by
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    rw [← map_sub]
    exact face01_preserves_pow k σ _ _ e
  have e12 : π (coordinateFace k σ 1 2 δ) = π (coordinateFace k σ 1 2 d) := by
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    rw [← map_sub]
    exact face12_preserves_pow k σ _ _ e
  have e02 : π (coordinateFace k σ 0 2 δ) = π (coordinateFace k σ 0 2 d) := by
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    rw [← map_sub]
    exact face02_preserves_pow k σ _ _ e
  have lp : coordinateFace k σ 0 1 (p - 1) ∈ J ^ 1 := by
    apply face01_preserves_pow k σ
    rwa [pow_one]
  have rq : coordinateFace k σ 1 2 (q - 1) ∈ J ^ 1 := by
    apply face12_preserves_pow k σ
    rwa [pow_one]
  have lδ := face01_preserves_pow k σ n δ he
  have rδ := face12_preserves_pow k σ n δ he
  have L : π (coordinateFace k σ 1 2 δ * coordinateFace k σ 0 1 (p-1)) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [pow_add]
    exact Ideal.mul_mem_mul rδ lp
  have R : π (coordinateFace k σ 1 2 (q-1) * coordinateFace k σ 0 1 δ) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [Nat.add_comm, pow_add]
    exact Ideal.mul_mem_mul rq lδ
  have hz : π (coordinateFace k σ 0 2 δ) =
      π (coordinateFace k σ 0 1 δ) + π (coordinateFace k σ 1 2 δ) := by
    change π (coordinateFace k σ 0 2 p) =
      π (coordinateFace k σ 1 2 p * coordinateFace k σ 0 1 p) at hp
    change π (coordinateFace k σ 0 2 q) =
      π (coordinateFace k σ 1 2 q * coordinateFace k σ 0 1 q) at hq
    have E : coordinateFace k σ 1 2 p * coordinateFace k σ 0 1 p -
        coordinateFace k σ 1 2 q * coordinateFace k σ 0 1 q =
      coordinateFace k σ 1 2 δ * coordinateFace k σ 0 1 (p-1) +
        coordinateFace k σ 1 2 (q-1) * coordinateFace k σ 0 1 δ +
          coordinateFace k σ 0 1 δ + coordinateFace k σ 1 2 δ := by
      simp only [δ, map_sub, map_one]
      ring
    calc
      π (coordinateFace k σ 0 2 δ) =
          π (coordinateFace k σ 0 2 p) - π (coordinateFace k σ 0 2 q) := by simp [δ]
      _ = π (coordinateFace k σ 0 1 δ) + π (coordinateFace k σ 1 2 δ) := by
        rw [hp, hq, ← map_sub, E, map_add, map_add, map_add, L, R, zero_add, zero_add]
  rw [e02, e01, e12] at hz
  have dz : d = 0 := by
    apply leading_face_additive_zero k σ n hn d (homogeneousComponent_isHomogeneous _ _)
    rw [map_add]
    exact hz
  rwa [dz, sub_zero] at e

end
end GLCJet.CoefficientJet
