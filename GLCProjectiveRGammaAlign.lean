import GLCProjectiveRGammaInjective
import GLCProjectiveRGammaMatrix

/-! Identify the actual cone with the successive stages, including degree −1 where the preceding term is zero. -/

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

def before : ℕ → ℤ
  | 0 => -1
  | n+1 => n

theorem before_succ (n : ℕ) : before n + 1 = (n : ℤ) := by
  cases n <;> rfl

def align : ∀ n : ℕ, (Q).X (before n) ≅ K.X n ⊞ (stage K n).B
  | 0 => coordinates (unit K) (-1) 0 rfl
  | n+1 => coordinates (unit K) n (n+1) rfl

theorem out_zero : biprod.desc ((unit K).f 0) ((injectives K).d (-1) 0) =
    (stage K 0).out := by
  apply biprod.hom_ext'
  · rw [biprod.inl_desc]
    rfl
  · exact (isZero_zero C).eq_of_src _ _

theorem out_succ (n : ℕ) :
    biprod.desc ((unit K).f (n+1)) ((injectives K).d n (n+1)) =
      (stage K (n+1)).out := by
  apply biprod.hom_ext'
  · rw [biprod.inl_desc]
    rfl
  · rw [biprod.inr_desc]
    exact CochainComplex.of_d _ _ (square K) n

theorem aligned (n : ℕ) :
    (Q).d (before n) n ≫ (align K (n+1)).hom =
      (align K n).hom ≫ (stage K n).step := by
  cases n with
  | zero =>
    have h := matrix (unit K) (-1) 0 1 rfl rfl
    rw [out_zero] at h
    exact h
  | succ n =>
    have h := matrix (unit K) n (n+1) (n+1+1) rfl rfl
    rw [out_succ] at h
    exact h

end
end GLC1.ProjectiveLine.Cartier.RGamma
