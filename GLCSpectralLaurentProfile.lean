import GLCSpectralLaurentAction
import Mathlib.Algebra.CharP.Two

/-! The remaining Tor degrees at the Laurent unit and composition on Tor₁. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped ZeroObject
namespace GLCSpectral.LaurentUnit.Derived.Change
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 130000
variable (k : Type u) [Field k]
attribute [local instance 5] residue
attribute [local instance high] Semiring.toModule
local notation "A" => LaurentPolynomial k
local notation "K" => ModuleCat.of A k
local notation "G" => tensorBy (R := A) k

/-- Compute the degree-zero homology of the same tensored resolution as torOne. -/
def torZero : ((Tor (ModuleCat.{u} A) 0).obj K).obj K ≅ K := by
  let C := tensored k
  have hf : C.d 1 0 = 0 := by
    change (G).map ((two (boundary k)).d 1 0) = 0
    rw [first, tensor_zero]
  have hg : C.d 0 0 = 0 := C.shape _ _ (by simp)
  exact (atUnit k).isoLeftDerivedObj G 0 ≪≫
    C.homologyIsoSc' 1 0 0 (by simp) (by simp) ≪≫
    (ShortComplex.LeftHomologyData.ofZeros (C.sc' 1 0 0) hf hg).homologyIso ≪≫ ρ_ K

theorem torHigher (n : ℕ) : IsZero (((Tor (ModuleCat.{u} A) (n+2)).obj K).obj K) := by
  refine IsZero.of_iso ?_ ((atUnit k).isoLeftDerivedObj G (n+2))
  erw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact ShortComplex.exact_of_isZero_X₂ _ ((G).map_isZero (isZero_zero _))

variable (F H : Lift k)

/-- First F, then H. In degree one, H acts on the coefficient from F. -/
def composeLift : Lift k where
  sub := H.sub.comp F.sub
  factor := H.factor * H.sub F.factor
  preserves x := (H.preserves _).trans (F.preserves x)
  relation := by
    rw [RingHom.comp_apply, F.relation, map_mul, H.relation, mul_assoc]

/-- Composition on both free terms, before tensoring with the residue field. -/
theorem compose_components (x : A) :
    let J := composeLift k F H
    value J.sub ((explicitLift k J).f 0) x =
      value H.sub ((explicitLift k H).f 0) (value F.sub ((explicitLift k F).f 0) x) ∧
    value J.sub ((explicitLift k J).f 1) x =
      value H.sub ((explicitLift k H).f 1) (value F.sub ((explicitLift k F).f 1) x) := by
  change (1 : A) * H.sub (F.sub x) = 1 * H.sub (1 * F.sub x) ∧
    H.factor * H.sub F.factor * H.sub (F.sub x) = H.factor * H.sub (F.factor * F.sub x)
  rw [one_mul,one_mul,one_mul,map_mul,mul_assoc]
  exact ⟨rfl,rfl⟩

theorem on_classes {f g : TorLine k ⟶ TorLine k}
    (h : ∀ a : k, f (cls k a) = g (cls k a)) : f = g := by
  apply (cancel_epi (torOne k).inv).mp
  apply ModuleCat.hom_ext
  exact LinearMap.ext h

theorem compose_action :
    changeTor k (composeLift k F H).sub (composeLift k F H).preserves =
      changeTor k F.sub F.preserves ≫ changeTor k H.sub H.preserves := by
  apply on_classes
  intro a
  rw [ModuleCat.comp_apply, acts, acts, acts]
  change cls k (atOne k (H.factor * H.sub F.factor) * a) = _
  rw [map_mul, H.preserves, mul_assoc]

/-- The map is determined by the substitution alone, without chosen factors. -/
theorem change_comp (σ τ : A →+* A)
    (h : ∀ x, atOne k (σ x) = atOne k x) (e : ∀ x, atOne k (τ x) = atOne k x) :
    changeTor k (τ.comp σ) (fun x => (e _).trans (h x)) =
      changeTor k σ h ≫ changeTor k τ e := by
  obtain ⟨v,hv⟩ := exists_factor k σ h
  obtain ⟨w,hw⟩ := exists_factor k τ e
  exact compose_action k ⟨σ,v,h,hv⟩ ⟨τ,w,e,hw⟩

theorem change_id : changeTor k (RingHom.id A) (fun _ => rfl) = 𝟙 (TorLine k) := by
  let I : Lift k := ⟨RingHom.id A,1,fun _ => rfl,(mul_one _).symm⟩
  apply on_classes
  intro a
  exact (acts k I a).trans (congrArg (cls k) (show atOne k 1 * a = a by simp))

local notation "S" => changeTor k (Lift.sub (square k)) (Lift.preserves (square k))
local notation "J" => changeTor k (Lift.sub (inverse k)) (Lift.preserves (inverse k))

theorem square_class (a : k) : S (cls k a) = cls k (2 * a) := by
  rw [acts]
  change cls k (atOne k (LaurentPolynomial.T 1 + 1) * a) = _
  simp [one_add_one_eq_two]

theorem inverse_class (a : k) : J (cls k a) = cls k (-a) := by
  rw [acts]
  change cls k (atOne k (-LaurentPolynomial.T (-1)) * a) = _
  simp

theorem inverse_twice : J ≫ J = 𝟙 (TorLine k) := by
  apply on_classes
  intro a
  rw [ModuleCat.comp_apply,inverse_class,inverse_class,neg_neg]
  rfl

theorem mixed : S ≫ J = J ≫ S ∧ (S ≫ J) (cls k 1) = cls k (-2) := by
  constructor
  · apply on_classes
    intro a
    rw [ModuleCat.comp_apply,ModuleCat.comp_apply,square_class,inverse_class,
      inverse_class,square_class,mul_neg]
  · rw [ModuleCat.comp_apply,square_class,inverse_class,mul_one]

theorem characteristic_two [CharP k 2] : S = 0 ∧ J = 𝟙 (TorLine k) := by
  constructor
  · apply on_classes
    intro a
    rw [square_class, CharTwo.two_eq_zero, zero_mul, cls, map_zero]
    rfl
  · apply on_classes
    intro a
    rw [inverse_class, CharTwo.neg_eq]
    rfl

/-- The factor of the composite has no constant term. Multiplying the two
unsubstituted factors would instead give constant term −1. -/
theorem mixed_constant :
    (composeLift k (square k) (inverse k)).factor 0 = 0 ∧
    ((inverse k).factor * (square k).factor) 0 = -1 := by
  open LaurentPolynomial in
    change (-T (-1) * invert (T 1 + 1) : A) 0 = 0 ∧
      (-T (-1) * (T 1 + 1) : A) 0 = -1
  rw [map_add, map_one, LaurentPolynomial.invert_T, neg_mul, neg_mul, mul_add, mul_add,
    mul_one,← LaurentPolynomial.T_add,← LaurentPolynomial.T_add]
  open LaurentPolynomial in
    change -((T (-1 + -1) : A) 0 + (T (-1) : A) 0) = 0 ∧
      -((T (-1 + 1) : A) 0 + (T (-1) : A) 0) = -1
  simp only [LaurentPolynomial.T_apply]
  norm_num

end
end GLCSpectral.LaurentUnit.Derived.Change
