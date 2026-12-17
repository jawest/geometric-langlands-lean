import GLCProjectiveRGammaStage
import GLCProjectiveRGammaCone

/-! An explicit complex of injectives in nonnegative degrees and the comparison from K. -/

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

variable [EnoughInjectives C]
def object : ℤ → C
  | .ofNat n => J K n
  | .negSucc _ => 0

def differential : ∀ i : ℤ, object K i ⟶ object K (i+1)
  | .ofNat n => arrow K n
  | .negSucc _ => 0

theorem square : ∀ i : ℤ, differential K i ≫ differential K (i+1) = 0
  | .ofNat n => arrow_arrow K n
  | .negSucc _ => Limits.zero_comp

def injectives : CochainComplex C ℤ := CochainComplex.of _ _ (square K)

theorem term_injective : ∀ i : ℤ, Injective ((injectives K).X i)
  | .ofNat _ => Injective.injective_under _
  | .negSucc _ => (isZero_zero C).injective

theorem nonnegative : (injectives K).IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  rintro (n|n) h
  · exact absurd h (show ¬ (n : ℤ) < 0 by omega)
  · exact isZero_zero _

def component : ∀ i : ℤ, K.X i ⟶ object K i
  | .ofNat n => insert K n
  | .negSucc _ => 0

variable [K.IsStrictlyGE 0]
def unit : K ⟶ injectives K where
  f := component K
  comm' := by
    intro i j h
    change i+1 = j at h
    subst j
    have hd : (injectives K).d i (i+1) = differential K i :=
      CochainComplex.of_d _ _ (square K) i
    rw [hd]
    match i with
    | .ofNat n => exact insert_arrow K n
    | .negSucc n =>
      exact (K.isZero_of_isStrictlyGE 0 _ (Int.negSucc_lt_zero n)).eq_of_src _ _

end
end GLC1.ProjectiveLine.Cartier.RGamma
