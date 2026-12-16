import GLCAffineCartierGlue
import GLCAffineCartierNumerator

/-!
# Module sheaves from Cartier matching pairs

Apply the two-open construction on the glued projective-line model.
The two projections recover the original affine tilde modules. The
matching condition on chart numerators is exactly the supplied transition.
This construction does not transport a connection to a sheaf.
-/

open CategoryTheory Opposite AlgebraicGeometry Polynomial GLCAffineOperator
open GLCAffineTildeHomUnique GLCSchemeModulePullback GLCSchemeModuleComposition
open GLC1.ProjectiveLine GLC1.ProjectiveLine.TwoChart
namespace GLCAffineCartier.Geometry
open Punctured TwoChart
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000

variable {k : Type u} [Field k] (P : Modules k)
local notation "j₀" => chartMap k Side.zero
local notation "j₁" => chartMap k Side.infinity
local notation "ι" => zeroMap k ≫ chartMap k Side.zero
local notation "e₀" => Classical.choose (zero_comparison P)
local notation "e₁" => Classical.choose (infinity_comparison P)
local notation "H" => intersection k

instance zero_open : IsOpenImmersion (zeroMap k) := by
  rw [← zero_projection]
  infer_instance

instance infinity_open : IsOpenImmersion (infinityMap k) := by
  rw [← infinity_projection]
  infer_instance

def sheaf : (model k).Modules := glue H e₀ e₁

def recoverZero : (pull j₀).obj (sheaf P) ≅ ModuleCat.tilde P.zero.affine :=
  leftIso H e₀ e₁

def recoverInfinity : (pull j₁).obj (sheaf P) ≅ ModuleCat.tilde P.infinity.affine :=
  rightIso H e₀ e₁

/-- The two recovered frames agree after comparison with the common
Laurent module. The infinity comparison already includes inversion. -/
theorem recover_transition :
    (Charts.onOverlap j₀ (zeroMap k) (ι) rfl (recoverZero P)).hom ≫ (e₀).hom =
    (Charts.onOverlap j₁ (infinityMap k) (ι) (H).w.symm (recoverInfinity P)).hom ≫ (e₁).hom :=
  overlap_square H e₀ e₁

def Represents (x : P.zero.affine) (y : P.infinity.affine)
    (s : (sheaf P).val.obj (op ⊤)) : Prop :=
  (left H e₀ e₁).val.app (op ⊤) s = numerator P.zero.affine ⊤ x ∧
  (right H e₀ e₁).val.app (op ⊤) s = numerator P.infinity.affine ⊤ y

theorem global_iff (x : P.zero.affine) (y : P.infinity.affine) :
    (∃! s, Represents P x y s) ↔
      chartValue P.zero x = reverseChange P (chartValue P.infinity y) := by
  refine (sections_iff H e₀ e₁ ⊤ (numerator P.zero.affine ⊤ x)
    (numerator P.infinity.affine ⊤ y)).trans ?_
  rw [first_top, second_top, (zero_comparison P).choose_spec x,
    (infinity_comparison P).choose_spec y]
  exact (numerator_injective (laurentModule P.zero)).eq_iff

private theorem numerator_zero {R : Type u} [CommRing R] (M : ModuleCat.{u} R) :
    numerator M ⊤ 0 = 0 :=
  (ModuleCat.Tilde.toOpen M ⊤).hom.map_zero

/-- The infinity generator gives a nonzero Laurent section in the common frame. -/
theorem pole_section (k : Type u) [Field k] :
    let Q := poleLine k
    let D := laurentModule Q.zero
    let a := (secondMap (intersection k) (infinity_comparison Q).choose).val.app (op ⊤)
      (numerator Q.infinity.affine ⊤ (1 : k[X]))
    a = numerator D ⊤ (IsLocalization.Away.invSelf (S := AwayX k) (X : k[X])) ∧
      a ≠ 0 := by
  intro Q D a
  have e : a = numerator D ⊤ (IsLocalization.Away.invSelf (S := AwayX k) (X : k[X])) :=
    (second_top (intersection k) (infinity_comparison Q).choose
      (numerator Q.infinity.affine ⊤ (1 : k[X]))).trans
        (((infinity_comparison Q).choose_spec (1 : k[X])).trans
          (congrArg (numerator D ⊤) (pole_value k)))
  exact ⟨e, fun h => pole_nonzero k (numerator_injective D
    (e.symm.trans (h.trans (numerator_zero D).symm)))⟩

/-- No global section has these two prescribed chart values. -/
theorem pole_obstruction (k : Type u) [Field k] :
    ¬ ∃ s, Represents (poleLine k) (0 : k[X]) (1 : k[X]) s := by
  rintro ⟨s, h₀, h₁⟩
  let Q := poleLine k
  have h := compatible (intersection k) (zero_comparison Q).choose
    (infinity_comparison Q).choose ⊤ s
  rw [h₀, h₁, first_top, (zero_comparison Q).choose_spec] at h
  apply (pole_section k).2
  exact h.symm.trans ((congrArg (numerator (laurentModule Q.zero) ⊤)
    (map_zero (chartValue Q.zero))).trans (numerator_zero _))

end
end GLCAffineCartier.Geometry
