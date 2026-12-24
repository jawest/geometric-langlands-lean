import GLCCurveExterior
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.LocalProperties.Submodule

/-!
# Restriction of the first relative exterior derivative

Use the alternating universal property in the target algebra. For a
localization, reading back into the localized source exterior square
allows principal opens to detect zero without a freeness hypothesis.
-/

open KaehlerDifferential TensorProduct
namespace GLCCurveExterior
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000

section Map
variable (k l A B : Type*) [CommRing k] [CommRing l] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k l] [Algebra k B] [Algebra A B] [Algebra l B]
  [IsScalarTower k A B] [IsScalarTower k l B] [SMulCommClass l A B]
local notation "δ" => KaehlerDifferential.map k l A B

/-- Apply the actual Kähler map in both slots, changing the scalar ring. -/
def mapTwo : (⋀[A]^2 (Ω[A⁄k])) →ₗ[A] (⋀[B]^2 (Ω[B⁄l])) :=
  let E := exteriorPower.ιMulti B 2 (M := Ω[B⁄l])
  let alt : AlternatingMap A (Ω[B⁄l]) (⋀[B]^2 (Ω[B⁄l])) (Fin 2) :=
    { toMultilinearMap := E.toMultilinearMap.restrictScalars A
      map_eq_zero_of_eq' := fun v _ _ h h' => E.map_eq_zero_of_eq v h h' }
  exteriorPower.alternatingMapLinearEquiv (alt.compLinearMap δ)

theorem mapTwo_wedge (x y : Ω[A⁄k]) :
    mapTwo k l A B (wedge A x y) = wedge B (δ x) (δ y) := by
  change mapTwo k l A B (exteriorPower.ιMulti A 2 ![x,y]) = _
  unfold mapTwo
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change exteriorPower.ιMulti B 2 (δ ∘ ![x,y]) = exteriorPower.ιMulti B 2 ![δ x,δ y]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem map_dOne (x : Ω[A⁄k]) :
    mapTwo k l A B (dOne k A x) = dOne l B (δ x) := by
  have hx : x ∈ Submodule.span A (Set.range (D k A)) := by
    rw [span_range_derivation]
    trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    rw [map_D, dOne_D, dOne_D, map_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | smul a x _ ih =>
    rw [dOne_smul, map_add, map_smul, mapTwo_wedge, map_D, ih, map_smul,
      ← IsScalarTower.algebraMap_smul B a (δ x), dOne_smul, IsScalarTower.algebraMap_smul]

end Map
section Local
universe u
variable (k A B : Type u) [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
local notation "δ" => KaehlerDifferential.map k k A B
local notation "Two" => (⋀[A]^2 (Ω[A⁄k]))

/-- Extend the original alternating product by scalars in both variables. -/
def pair [Algebra.FormallyEtale A B] :
    Ω[B⁄k] →ₗ[B] Ω[B⁄k] →ₗ[B] (B ⊗[A] Two) :=
  let e := (tensorKaehlerEquivOfFormallyEtale k A B).symm.toLinearMap
  (((LinearMap.baseChangeHom A B (Ω[A⁄k]) Two).comp (wedge A)).liftBaseChange B).compl₁₂ e e

theorem pair_map [Algebra.FormallyEtale A B] (x y : Ω[A⁄k]) :
    pair k A B (δ x) (δ y) = (1 : B) ⊗ₜ[A] wedge A x y := by
  have h (z : Ω[A⁄k]) : (tensorKaehlerEquivOfFormallyEtale k A B).symm (δ z) =
      (1 : B) ⊗ₜ[A] z := by
    rw [LinearEquiv.symm_apply_eq, tensorKaehlerEquivOfFormallyEtale_apply,
      mapBaseChange_tmul, one_smul]
  simp only [pair, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, h,
    LinearMap.liftBaseChange_one_tmul, LinearMap.comp_apply, LinearMap.baseChangeHom_apply,
    LinearMap.baseChange_tmul]

variable (S : Submonoid A) [IsLocalization S B]

include S in
/-- Clear one denominator on the diagonal to check alternation. -/
theorem pair_self [Algebra.FormallyEtale A B] (x : Ω[B⁄k]) :
    pair k A B x x = 0 := by
  obtain ⟨⟨y,s⟩,h⟩ := IsLocalizedModule.surj S δ x
  change (s : A) • x = δ y at h
  rw [← IsScalarTower.algebraMap_smul B] at h
  have hu := IsLocalization.map_units B s
  apply hu.smul_eq_zero.mp
  apply hu.smul_eq_zero.mp
  have hz : wedge A y y = 0 :=
    (exteriorPower.ιMulti A 2).map_eq_zero_of_eq ![y,y] (i := 0) (j := 1) rfl (by decide)
  have hp := pair_map k A B y y
  rw [hz, tmul_zero, ← h, map_smul, map_smul, LinearMap.smul_apply] at hp
  exact hp

/-- Read a wedge over the localization in the localization of the old exterior square. -/
def readBack [Algebra.FormallyEtale A B] :
    (⋀[B]^2 (Ω[B⁄k])) →ₗ[B] B ⊗[A] Two :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun v => pair k A B (v 0) (v 1)
      map_update_add' := by
        intro _ v i x y
        fin_cases i <;> simp [Function.update_apply]
      map_update_smul' := by
        intro _ v i a x
        fin_cases i <;> simp [Function.update_apply]
      map_eq_zero_of_eq' := by
        intro v i j h hij
        fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | skip
        · change v 0 = v 1 at h
          rw [h, pair_self k A B S]
        · change v 1 = v 0 at h
          rw [h, pair_self k A B S] }

theorem readBack_wedge [Algebra.FormallyEtale A B] (x y : Ω[B⁄k]) :
    readBack k A B S (wedge B x y) = pair k A B x y := by
  change readBack k A B S (exteriorPower.ιMulti B 2 ![x,y]) = _
  rw [readBack, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

theorem readBack_map [Algebra.FormallyEtale A B] (z : Two) :
    readBack k A B S (mapTwo k k A B z) = (1 : B) ⊗ₜ[A] z := by
  have hz : z ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A 2 (M := Ω[A⁄k]))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v,rfl⟩ := hz
    have h : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    rw [h]
    change readBack k A B S (mapTwo k k A B (wedge A (v 0) (v 1))) =
      (1 : B) ⊗ₜ[A] wedge A (v 0) (v 1)
    rw [mapTwo_wedge, readBack_wedge, pair_map]
  | zero => rw [map_zero, map_zero, tmul_zero]
  | add z w _ _ hz hw => rw [map_add, map_add, hz, hw, tmul_add]
  | smul a z _ ih =>
    rw [map_smul, LinearMap.map_smul_of_tower, ih, ← TensorProduct.tmul_smul]

include S in
theorem tensor_zero_of_mapTwo (z : Two) (h : mapTwo k k A B z = 0) :
    (1 : B) ⊗ₜ[A] z = 0 := by
  letI : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization S
  rw [← readBack_map k A B S, h, map_zero]

include S in
/-- Exact denominator criterion, also over rings with zero divisors. -/
theorem mapTwo_zero_iff (z : Two) :
    mapTwo k k A B z = 0 ↔ ∃ s : S, (s : A) • z = 0 := by
  constructor
  · intro h
    exact (IsLocalizedModule.eq_zero_iff S (TensorProduct.mk A B Two 1)).mp
      (tensor_zero_of_mapTwo k A B S z h)
  · rintro ⟨s,h⟩
    apply (IsLocalization.map_units B s).smul_eq_zero.mp
    rw [IsScalarTower.algebraMap_smul, ← map_smul, h, map_zero]

/-- A spanning family of principal opens detects zero in the exterior square. -/
theorem detect (s : Set A) (hs : Ideal.span s = ⊤) (z : Two)
    (h : ∀ r : s, mapTwo k k A (Localization.Away r.val) z = 0) : z = 0 := by
  apply Module.eq_zero_of_isLocalized_span s hs
    (fun r => Localization.Away r.val ⊗[A] Two)
    (fun r => TensorProduct.mk A (Localization.Away r.val) Two 1) z
  intro r
  exact tensor_zero_of_mapTwo k A _ (Submonoid.powers r.val) z (h r)

end Local
end
end GLCCurveExterior
