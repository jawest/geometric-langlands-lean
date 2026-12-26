import GLCAmitsurBounded
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

/-! Three free terms for the regular sequence 2, X over ℤ[X].
The quotient is represented by good truncation at the last term. -/
open CategoryTheory CategoryTheory.Limits GLCAmitsurRoof Polynomial
open HomologicalComplex hiding X
open scoped ZeroObject
namespace GLCBoundedKoszul
noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 200000

abbrev R := Polynomial ℤ
abbrev line := ModuleCat.of R R
abbrev plane := ModuleCat.of R (R × R)

def column : line ⟶ plane :=
  ModuleCat.ofHom (((X:R) • (LinearMap.id : R →ₗ[R] R)).prod ((-2:R) • LinearMap.id))

def row : plane ⟶ line :=
  ModuleCat.ofHom ((2:R) • (LinearMap.fst R R R) + (X:R) • LinearMap.snd R R R)

theorem zero_pair : column ≫ row = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change (2:R)*(X*t)+X*(-2*t) = 0
  ring

theorem left_exact : Mono column := by
  apply (ModuleCat.mono_iff_injective _).mpr
  intro s t e
  exact mul_left_cancel₀ (X_ne_zero (R := ℤ)) (show (X:R)*s = X*t from congrArg Prod.fst e)

theorem middle : ∀ z : R × R, row z = 0 → ∃ t : R, column t = z := by
  rintro ⟨x,y⟩ h
  change (2:R)*x + X*y = 0 at h
  have z := congrArg (eval (0:ℤ)) h
  simp at z
  obtain ⟨t,rfl⟩ := X_dvd_iff.mpr (show x.coeff 0 = 0 by
    rw [coeff_zero_eq_eval_zero]; omega)
  refine ⟨t,Prod.ext rfl ?_⟩
  change (-2:R)*t = y
  apply mul_left_cancel₀ (X_ne_zero (R := ℤ))
  rw [eq_neg_of_add_eq_zero_right h]
  ring

def terms : ℤ → ModuleCat R
  | .ofNat 0 => line
  | .ofNat 1 => plane
  | .ofNat 2 => line
  | _ => 0

def delta : ∀ i, terms i ⟶ terms (i+1)
  | .ofNat 0 => column
  | .ofNat 1 => row
  | _ => 0

theorem sq : ∀ i, delta i ≫ delta (i+1) = 0
  | .ofNat 0 => zero_pair
  | .ofNat 1 => Limits.comp_zero
  | .ofNat (_+2) => Limits.zero_comp
  | .negSucc _ => Limits.zero_comp

abbrev K : ZCh R := CochainComplex.of terms delta sq
theorem d0 : K.d 0 1 = column := CochainComplex.of_d terms delta sq 0
theorem d1 : K.d 1 2 = row := CochainComplex.of_d terms delta sq 1

theorem proj : ∀ i, Projective (K.X i)
  | .ofNat 0 => show Projective line from IsProjective.iff_projective.mp inferInstance
  | .ofNat 1 => show Projective plane from IsProjective.iff_projective.mp inferInstance
  | .ofNat 2 => show Projective line from IsProjective.iff_projective.mp inferInstance
  | .ofNat (_+3) => show Projective (0 : ModuleCat R) from inferInstance
  | .negSucc _ => show Projective (0 : ModuleCat R) from inferInstance

theorem below : K.IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  cases i with
  | ofNat n => change (n : ℤ) < 0 at hi; omega
  | negSucc n => exact isZero_zero _

theorem above : K.IsStrictlyLE 2 := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = ((n+3:ℕ) : ℤ) := ⟨(i-3).toNat,by omega⟩
  exact isZero_zero _

abbrev S := K.truncGE 2
abbrev s : K ⟶ S := K.πTruncGE 2
attribute [local instance] below above

theorem quasi : QuasiIso s := by
  rw [s, CochainComplex.quasiIso_πTruncGE_iff, CochainComplex.isGE_iff]
  intro i hi
  by_cases h : i < 0
  · apply ShortComplex.exact_of_isZero_X₂
    exact K.isZero_of_isStrictlyGE 0 i h
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [exactAt_iff' K (-1) 0 1 (ComplexShape.prev_eq' _ (by decide))
      (ComplexShape.next_eq' _ (by decide))]
    apply (ShortComplex.exact_iff_mono _ (show K.d (-1) 0 = 0 from
      (K.isZero_of_isStrictlyGE 0 (-1) (by decide)).eq_of_src _ _)).mpr
    change Mono (K.d 0 1)
    rw [d0]
    exact left_exact
  · rw [exactAt_iff' K 0 1 2 (ComplexShape.prev_eq' _ (by decide))
      (ComplexShape.next_eq' _ (by decide)),ShortComplex.moduleCat_exact_iff]
    change ∀ z, K.d 1 2 z = 0 → ∃ t, K.d 0 1 t = z
    rw [d0,d1]
    exact middle

end
end GLCBoundedKoszul
