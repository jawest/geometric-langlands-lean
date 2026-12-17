import GLCProjectiveCartierTotalRows
import GLCProjectiveCartierFormSumComponent
import Mathlib.Algebra.Field.ZMod

/-! The partial inverse of the diagonal differential as a morphism of scheme modules. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
namespace GLC1.ProjectiveLine.Cartier.Pushed
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 250000
open TwoChart
variable (k : Type u) [Field k]
local notation "Z" => model k

open FormSum
variable (p : ℕ) [NeZero p] [CharP k p]

def recip (i : Fin p) : ℕ := ((i.val : ZMod p)⁻¹).val

theorem mul_recip (i : Fin p) (hi : i.val ≠ 0) : ((i.val * recip p i : ℕ) : k) = 1 := by
  letI := CharP.char_is_prime_of_pos k p
  have hn : (i.val : ZMod p) ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi) i.isLt
      ((CharP.cast_eq_zero_iff (ZMod p) p _).mp h)
  have he : ((i.val * recip p i : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_mul, recip, ZMod.natCast_zmod_val, mul_inv_cancel₀ hn]
  simpa only [map_natCast, map_one] using congrArg (ZMod.castHom (dvd_refl p) k) he

omit [CharP k p] [NeZero p] in
private theorem scalar_id (M : (Z).Modules) (n : ℕ) (hn : (n : k) = 1) :
    n • 𝟙 M = 𝟙 M := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  rintro ⟨U⟩
  apply ConcreteCategory.hom_ext
  intro x
  let ev : (M ⟶ M) →+ S k M U :=
    ⟨⟨fun t => t.val.app (op U) x, rfl⟩, fun _ _ => rfl⟩
  change ev (n • 𝟙 M) = ev (𝟙 M)
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul k, hn, one_smul]

def back (i : Fin p) : line k p i ⟶ PowerSum.line k p i :=
  if hi : i.val = 0 then 0 else
    recip p i • eqToHom (congrArg (Equalizer.sheaf k) (weight_eq p i hi).symm)

theorem entry_back (i : Fin p) (hi : i.val ≠ 0) :
    entry k p i ≫ back k p i = 𝟙 _ := by
  rw [entry, back, dif_neg hi, dif_neg hi, Preadditive.nsmul_comp,
    Preadditive.comp_nsmul, eqToHom_trans, eqToHom_refl, smul_smul]
  exact scalar_id k _ _ (mul_recip k p i hi)

theorem back_entry (i : Fin p) (hi : i.val ≠ 0) :
    back k p i ≫ entry k p i = 𝟙 _ := by
  rw [entry, back, dif_neg hi, dif_neg hi, Preadditive.nsmul_comp,
    Preadditive.comp_nsmul, eqToHom_trans, eqToHom_refl, smul_smul, Nat.mul_comm]
  exact scalar_id k _ _ (mul_recip k p i hi)

end
end GLC1.ProjectiveLine.Cartier.Pushed
