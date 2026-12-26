import GLCJetAtlasBasis

/-! Recognition of the endpoint extension in a chart by uniqueness
of a nilpotent lift, including comparison across chart choices. -/
open MvPolynomial
namespace GLCJet.Atlas
open MixedPairCoordinates EtaleAugmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1400
set_option maxRecDepth 2500

variable (k : Type u) [CommRing k] (σ : Type u) (B : Type u) [CommRing B] [Algebra k B]
variable [Algebra (MvPolynomial σ k) B] [IsScalarTower k (MvPolynomial σ k) B]
variable [Algebra.FormallyEtale (MvPolynomial σ k) B]
local notation "P₀" => MvPolynomial σ k
local notation "E" => etalePairCoordinateEquiv k σ B
local notation "R" => LocalChart.right k B
local notation "L" => LocalChart.left k B
local notation "D" => MvPolynomial σ B
local notation "I" => variablesIdeal σ B

def endpoint (n : ℕ) : B →+* (D ⧸ I^(n+1)) :=
  (E n).toRingHom.comp (R n).toRingHom

theorem endpoint_coord (n : ℕ) (i : σ) :
    endpoint k σ B n (coord k σ B i) =
      Ideal.Quotient.mk _ (C (coord k σ B i) + X i) := by
  have h := delta_image k σ B n i
  rw [delta,map_sub,left_image] at h
  rw [map_add]
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

def origin (n : ℕ) : (D ⧸ I^(n+1)) →+* (D ⧸ I) :=
  Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero n))

theorem endpoint_origin (n : ℕ) (b : B) :
    origin σ B n (endpoint k σ B n b) = Ideal.Quotient.mk I (C b) := by
  have h : R 0 b = L 0 b := by
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    rw [zero_add,pow_one]
    exact KaehlerDifferential.one_smul_sub_smul_one_mem_ideal k b
  have hr := etalePairCoordinate_restrict k σ B (Nat.zero_le n) (R n b)
  change _ = E 0 (R 0 b) at hr
  rw [h,left_image] at hr
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective (E n (R n b))
  change origin σ B n (E n (R n b)) = _
  rw [← hp] at hr ⊢
  exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    (by simpa only [zero_add,pow_one] using
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hr)

/-- An extension need only agree on the chosen polynomial algebra and
on the reduced quotient by the variables. -/
theorem endpoint_unique (n : ℕ) (f : B →+* (D ⧸ I^(n+1)))
    (hp : ∀ p : P₀, f (algebraMap P₀ B p) = endpoint k σ B n (algebraMap P₀ B p))
    (h0 : ∀ b, origin σ B n (f b) = Ideal.Quotient.mk I (C b)) :
    f = endpoint k σ B n := by
  let a := (endpoint k σ B n).comp (algebraMap P₀ B)
  letI : Algebra P₀ (D ⧸ I^(n+1)) := a.toAlgebra
  letI : Algebra P₀ (D ⧸ I) := ((origin σ B n).comp a).toAlgebra
  let g : (D ⧸ I^(n+1)) →ₐ[P₀] (D ⧸ I) := { origin σ B n with commutes' := fun _ => rfl }
  let u : B →ₐ[P₀] (D ⧸ I^(n+1)) := { f with commutes' := hp }
  let v : B →ₐ[P₀] (D ⧸ I^(n+1)) := { endpoint k σ B n with commutes' := fun _ => rfl }
  have hn : RingHom.ker g.toRingHom ^ (n+1) = ⊥ :=
    @quotientReduction_ker_pow B D _ _ _ I n
  have h : g.comp u = g.comp v := by
    apply AlgHom.ext
    intro b
    exact (h0 b).trans (endpoint_origin k σ B n b).symm
  exact congrArg AlgHom.toRingHom
    (Algebra.FormallyUnramified.lift_unique' g ⟨n+1,hn⟩ u v h)

end
end GLCJet.Atlas
