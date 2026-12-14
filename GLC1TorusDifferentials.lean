import GLC1TorusPunctured

/-!
# Kähler differentials on the punctured affine line

On S = k[X, X⁻¹], contraction with the localized coordinate derivation
identifies the relative differential module with S. We use this to
compare the torus horizontal test with the trivial connection on D(X).
-/

set_option warningAsError true

open GLCAffineOperator Polynomial KaehlerDifferential

namespace GLC1.Torus.PuncturedLine

noncomputable section

variable {k : Type*} [CommRing k]

local notation "x₀" => algebraMap k[X] (AwayX k) (X : k[X])

/-- Derivations into any module agree on the whole localization as soon
as they agree on X. Multiply by a unit to clear the denominator. -/
theorem derivation_ext {M : Type*} [AddCommGroup M] [Module k M] [Module (AwayX k) M]
    {d e : Derivation k (AwayX k) M} (hx : d x₀ = e x₀) : d = e := by
  apply Derivation.ext
  intro s
  obtain ⟨n, p, hs⟩ := IsLocalization.Away.surj (X : k[X]) s
  have hp : d (algebraMap k[X] (AwayX k) p) = e (algebraMap k[X] (AwayX k) p) := by
    rw [← aeval_X_left_apply p, ← aeval_algebraMap_apply, d.map_aeval, e.map_aeval, hx]
  rw [← hs, d.leibniz, e.leibniz, d.leibniz_pow, e.leibniz_pow, hx] at hp
  exact ((IsLocalization.Away.algebraMap_isUnit (S := AwayX k) (X : k[X])).pow n).smul_left_cancel.mp
    (add_left_cancel hp)

variable (k) in
/-- Contraction with ∂/∂X, with inverse given by multiplication by dX. -/
def kaehlerEquiv : Ω[AwayX k⁄k] ≃ₗ[AwayX k] AwayX k :=
  LinearEquiv.ofLinear (derivAwayX k).liftKaehlerDifferential
    (LinearMap.toSpanSingleton (AwayX k) _ (D k (AwayX k) x₀))
    (by
      apply LinearMap.ext
      intro a
      rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, map_smul,
        Derivation.liftKaehlerDifferential_comp_D, derivAwayX_apply_X, smul_eq_mul, mul_one]
      rfl)
    (by
      apply Derivation.liftKaehlerDifferential_unique
      apply derivation_ext
      change (derivAwayX k).liftKaehlerDifferential (D k (AwayX k) x₀) •
        D k (AwayX k) x₀ = D k (AwayX k) x₀
      rw [Derivation.liftKaehlerDifferential_comp_D, derivAwayX_apply_X, one_smul])

theorem kaehlerEquiv_D (s : AwayX k) :
    kaehlerEquiv k (D k (AwayX k) s) = derivAwayX k s :=
  Derivation.liftKaehlerDifferential_comp_D _ _

theorem kaehlerEquiv_symm (a : AwayX k) :
    (kaehlerEquiv k).symm a = a • D k (AwayX k) x₀ := rfl

/-- Every relative one-form has a unique coefficient in the basis dX. -/
theorem existsUnique_smul_dX (ω : Ω[AwayX k⁄k]) :
    ∃! a : AwayX k, a • D k (AwayX k) x₀ = ω := by
  exact ⟨kaehlerEquiv k ω, (kaehlerEquiv k).symm_apply_apply ω,
    fun _ ha => (kaehlerEquiv k).symm.injective (ha.trans ((kaehlerEquiv k).symm_apply_apply ω).symm)⟩

variable (k) in
theorem span_dX : Submodule.span (AwayX k) {D k (AwayX k) x₀} = ⊤ :=
  Submodule.eq_top_iff'.mpr fun ω =>
    Submodule.mem_span_singleton.mpr (existsUnique_smul_dX ω).exists

theorem D_eq_smul_dX (s : AwayX k) :
    D k (AwayX k) s = derivAwayX k s • D k (AwayX k) x₀ := by
  rw [← kaehlerEquiv_symm, ← kaehlerEquiv_D, LinearEquiv.symm_apply_apply]

theorem D_eq_zero_iff (s : AwayX k) :
    D k (AwayX k) s = 0 ↔ derivAwayX k s = 0 := by
  rw [← (kaehlerEquiv k).map_eq_zero_iff, kaehlerEquiv_D]

variable (k) in
/-- The inverse Leibniz rule directly in the module of differentials. -/
theorem D_invX :
    let u := IsLocalization.Away.invSelf (S := AwayX k) (X : k[X])
    D k (AwayX k) u = -(u ^ 2) • D k (AwayX k) x₀ :=
  (D k (AwayX k)).leibniz_of_mul_eq_one
    ((mul_comm _ _).trans (IsLocalization.Away.mul_invSelf _))

/-- The trivial connection in free coordinates on the punctured line. -/
def connection (k : Type*) [CommRing k] (ι : Type*) :
    (ι → AwayX k) →ₗ[k] (ι → Ω[AwayX k⁄k]) :=
  (D k (AwayX k)).toLinearMap.compLeft ι

variable {K : Type*} [Field K] {ι : Type*}

/-- The earlier coordinate test is equivalent to vanishing of the full
relative differential, for arbitrary localized coefficients. -/
theorem connection_zero_iff (s : ι → AwayX K) :
    connection K ι s = 0 ↔ coordinateDerivative K ι s = 0 := by
  constructor
  · exact fun h => funext fun i => (D_eq_zero_iff (s i)).mp (congrFun h i)
  · exact fun h => funext fun i => (D_eq_zero_iff (s i)).mpr (congrFun h i)

variable [CharZero K]

theorem D_zero_iff_constant (s : AwayX K) :
    D K (AwayX K) s = 0 ↔ ∃ c : K, s = algebraMap K (AwayX K) c :=
  (D_eq_zero_iff s).trans (deriv_eq_zero_iff s)

/-- Apply the single-point test with horizontality expressed by Kähler differentials. -/
theorem chevalley_of_connection_eq_zero [Fintype ι] [DecidableEq ι] (a : K) (ha : a ≠ 0)
    (A : (ι → AwayX K) →ₗ[AwayX K] AwayX K)
    (hA : connection K ι (fun i => A (Pi.single i 1)) = 0) :
    InChevalleyZeroFiber K (baseChangeCovector (evalAt a ha) A) ↔ A = 0 :=
  chevalley_at_iff a ha A ((connection_zero_iff _).mp hA)

end

end GLC1.Torus.PuncturedLine
