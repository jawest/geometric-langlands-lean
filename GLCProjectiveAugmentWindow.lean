import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.QuasiIso

/-! Three consecutive terms in degrees 0, 1, 2 with zero outside. The acyclic quotient test uses the long exact sequence. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Augmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

open scoped ZeroObject
variable {C : Type*} [Category C] [Abelian C]

def term (S : ShortComplex C) : ℤ → C
  | .ofNat 0 => S.X₁
  | .ofNat 1 => S.X₂
  | .ofNat 2 => S.X₃
  | _ => 0

def diff (S : ShortComplex C) : ∀ i : ℤ, term S i ⟶ term S (i + 1)
  | .ofNat 0 => S.f
  | .ofNat 1 => S.g
  | _ => 0

theorem square (S : ShortComplex C) : ∀ i : ℤ, diff S i ≫ diff S (i+1) = 0
  | .ofNat 0 => S.zero
  | .ofNat 1 => Limits.comp_zero
  | .ofNat (_+2) => Limits.zero_comp
  | .negSucc _ => Limits.zero_comp

def window (S : ShortComplex C) : CochainComplex C ℤ :=
  CochainComplex.of _ _ (square S)

variable {S T : ShortComplex C}
def component (φ : S ⟶ T) : ∀ i : ℤ, term S i ⟶ term T i
  | .ofNat 0 => φ.τ₁
  | .ofNat 1 => φ.τ₂
  | .ofNat 2 => φ.τ₃
  | _ => 0

def chain (φ : S ⟶ T) : window S ⟶ window T :=
  CochainComplex.ofHom _ _ _ _ _ _ (component φ) (by
    rintro (_|_)
    · rename_i n
      match n with
      | 0 => exact φ.comm₁₂
      | 1 => exact φ.comm₂₃
      | _+2 => exact Limits.comp_zero.trans Limits.zero_comp.symm
    · simp [diff])

theorem acyclic_quotient {R : ShortComplex (CochainComplex C ℤ)} (h : R.ShortExact)
    (e : ∀ i, R.X₃.ExactAt i) : QuasiIso R.f := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have prev := h.homology_exact₁ (i-1) i (show i - 1 + 1 = i by omega)
  have now := h.homology_exact₂ i
  haveI : Mono (HomologicalComplex.homologyMap R.f i) :=
    (ShortComplex.exact_iff_mono _ ((e (i-1)).isZero_homology.eq_of_src _ _)).mp prev
  haveI : Epi (HomologicalComplex.homologyMap R.f i) :=
    (ShortComplex.exact_iff_epi _ ((e i).isZero_homology.eq_of_tgt _ _)).mp now
  exact isIso_of_mono_of_epi _

end
end GLC1.ProjectiveLine.Cartier.Augmentation
