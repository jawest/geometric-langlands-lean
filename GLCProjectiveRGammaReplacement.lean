import GLCProjectiveRGammaAlign

/-! Exactness of the cone, hence an injective replacement of every nonnegative complex over an abelian category with enough injectives. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.RGamma
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

open scoped ZeroObject
open Preadditive
variable {C : Type*} [Category C] [Abelian C] (K : CochainComplex C ℤ)
open CochainComplex
variable [EnoughInjectives C] [K.IsStrictlyGE 0]
local notation "Q" => mappingCone (unit K)

theorem below (i : ℤ) (hi : i < -1) : IsZero ((Q).X i) := by
  haveI := nonnegative K
  exact cone_zero (unit K) i (K.isZero_of_isStrictlyGE 0 _ (by omega))
    ((injectives K).isZero_of_isStrictlyGE 0 _ (by omega))

theorem at_start : (Q).ExactAt (-1) := by
  rw [HomologicalComplex.exactAt_iff' _ (-2) (-1) 0
    (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl)]
  let s := stage K 0
  have e : (Q).sc' (-2) (-1) 0 ≅ ShortComplex.mk s.prev s.step s.square :=
    ShortComplex.isoMk ((below K (-2) (by decide)).iso (isZero_zero C))
      (align K 0) (align K 1) ((below K (-2) (by decide)).eq_of_src _ _)
      (aligned K 0).symm
  exact (ShortComplex.exact_iff_of_iso e).mpr s.exact

theorem at_nat (n : ℕ) : (Q).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff' _ (before n) n (n+1)
    (ComplexShape.prev_eq' _ (before_succ n)) (ComplexShape.next_eq' _ rfl)]
  let s := stage K (n+1)
  have e : (Q).sc' (before n) n (n+1) ≅ ShortComplex.mk s.prev s.step s.square :=
    ShortComplex.isoMk (align K n) (align K (n+1)) (align K (n+1+1))
      (aligned K n).symm (aligned K (n+1)).symm
  exact (ShortComplex.exact_iff_of_iso e).mpr s.exact

theorem unit_quasi : QuasiIso (unit K) := by
  apply (cone_iff _).mpr
  intro i
  match i with
  | .ofNat n => exact at_nat K n
  | .negSucc 0 => exact at_start K
  | .negSucc (n+1) =>
    exact ShortComplex.exact_of_isZero_X₂ _ (below K _ (by
      change -((n : ℤ)+1+1) < -1
      omega))

end
end GLC1.ProjectiveLine.Cartier.RGamma
