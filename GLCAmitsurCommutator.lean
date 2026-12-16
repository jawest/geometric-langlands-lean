import GLCAmitsurConnection

/-!
# Commutators of two horizontal operators under Amitsur recovery

We fix two compatible pairs of derivations. The commutator convention
is first operator after second, minus second after first. Commuting
scalar derivations make this an endomorphism over the coefficient ring.
-/

open TensorProduct
open GLCAmitsurCoaction (Datum invariants)
open GLCAmitsurEffective (recover)

namespace GLCAmitsurConnection
noncomputable section
universe u v w z
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

variable {k : Type u} {A : Type v} {B : Type w}
  [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  {d₁ d₂ : Derivation k A A} {e₁ e₂ : Derivation k B B}

section Operators
variable {M : Type z} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  (C₁ : Connection d₁ M) (C₂ : Connection d₂ M)

/-- The commutator is always k-linear. -/
def commutator : M →ₗ[k] M := C₁.op.comp C₂.op - C₂.op.comp C₁.op

theorem commutator_apply (x : M) :
    commutator C₁ C₂ x = C₁.op (C₂.op x) - C₂.op (C₁.op x) := rfl

theorem commutator_eq_zero_iff :
    commutator C₁ C₂ = 0 ↔ Function.Commute C₁.op C₂.op := by
  constructor
  · intro h x
    exact sub_eq_zero.mp (LinearMap.congr_fun h x)
  · intro h
    exact LinearMap.ext fun x => sub_eq_zero.mpr (h x)

/-- The scalar correction is precisely the commutator of the derivations. -/
theorem commutator_smul (a : A) (x : M) :
    commutator C₁ C₂ (a • x) =
      (d₁ (d₂ a) - d₂ (d₁ a)) • x + a • commutator C₁ C₂ x := by
  simp only [commutator_apply, C₁.leibniz, C₂.leibniz, map_add, sub_smul, smul_sub]
  abel

/-- Curvature in these two commuting directions as an A-linear map. -/
def curvature (hd : Function.Commute d₁ d₂) : M →ₗ[A] M where
  toFun := commutator C₁ C₂
  map_add' := map_add _
  map_smul' a x := by
    rw [commutator_smul, hd a, sub_self, zero_smul, zero_add, RingHom.id_apply]

theorem curvature_apply (hd : Function.Commute d₁ d₂) (x : M) :
    curvature C₁ C₂ hd x = commutator C₁ C₂ x := rfl

end Operators

variable [Algebra A B] [IsScalarTower k A B]
  (h₁ : ∀ a : A, e₁ (algebraMap A B a) = algebraMap A B (d₁ a))
  (h₂ : ∀ a : A, e₂ (algebraMap A B a) = algebraMap A B (d₂ a))

section Extend
variable {M : Type z} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  (C₁ : Connection d₁ M) (C₂ : Connection d₂ M)

/-- One composition displays both mixed terms before antisymmetrization. -/
theorem extend_comp_tmul (b : B) (x : M) :
    (extend h₁ C₁).op ((extend h₂ C₂).op (b ⊗ₜ[A] x)) =
      (e₁ (e₂ b) ⊗ₜ[A] x + e₂ b ⊗ₜ[A] C₁.op x) +
      (e₁ b ⊗ₜ[A] C₂.op x + b ⊗ₜ[A] C₁.op (C₂.op x)) := by
  rw [extend_tmul, map_add, extend_tmul, extend_tmul]

/-- The two mixed terms occur in both orders. This computation precedes
any assumption that the scalar derivations commute. -/
theorem extend_commutator_tmul (b : B) (x : M) :
    commutator (extend h₁ C₁) (extend h₂ C₂) (b ⊗ₜ[A] x) =
      (e₁ (e₂ b) - e₂ (e₁ b)) ⊗ₜ[A] x + b ⊗ₜ[A] commutator C₁ C₂ x := by
  rw [commutator_apply, extend_comp_tmul, extend_comp_tmul, commutator_apply, sub_tmul, tmul_sub]
  -- Both e₂(b) ⊗ C₁(x) and e₁(b) ⊗ C₂(x) cancel.
  abel

/-- In commuting directions the entire curvature is extended by scalars. -/
theorem curvature_extend (hd : Function.Commute d₁ d₂) (he : Function.Commute e₁ e₂) :
    curvature (extend h₁ C₁) (extend h₂ C₂) he =
      AlgebraTensorModule.lTensor B B (curvature C₁ C₂ hd) := by
  refine LinearMap.ext fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b x =>
    rw [curvature_apply, extend_commutator_tmul, he b, sub_self, zero_tmul, zero_add,
      AlgebraTensorModule.lTensor_tmul, curvature_apply]

theorem extend_commutator_zero (he : Function.Commute e₁ e₂)
    (h : commutator C₁ C₂ = 0) : commutator (extend h₁ C₁) (extend h₂ C₂) = 0 := by
  refine LinearMap.ext fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b x => rw [extend_commutator_tmul, he b, sub_self, zero_tmul, h]; simp

/-- Faithful flatness reflects vanishing for an arbitrary pair on M. -/
theorem extend_commutator_zero_iff [Module.FaithfullyFlat A B] (he : Function.Commute e₁ e₂) :
    commutator (extend h₁ C₁) (extend h₂ C₂) = 0 ↔ commutator C₁ C₂ = 0 := by
  refine ⟨fun h => ?_, extend_commutator_zero h₁ h₂ C₁ C₂ he⟩
  refine LinearMap.ext fun x => GLCAmitsurModule.unit_injective A B M ?_
  have hx := LinearMap.congr_fun h ((1 : B) ⊗ₜ[A] x)
  rw [extend_commutator_tmul, he 1, sub_self, zero_tmul, zero_add, LinearMap.zero_apply] at hx
  rw [LinearMap.zero_apply, map_zero]
  exact hx

end Extend

section Descend
variable {P : Type z} [AddCommGroup P] [Module k P] [Module A P] [Module B P]
  [IsScalarTower k A P] [IsScalarTower k B P] [IsScalarTower A B P]
  (D : Datum A B P) (N₁ : Connection e₁ P) (N₂ : Connection e₂ P)
  (H₁ : Horizontal h₁ D N₁) (H₂ : Horizontal h₂ D N₂)

local notation "L₁" => descend h₁ D N₁ H₁
local notation "L₂" => descend h₂ D N₂ H₂

/-- Both horizontal operators restrict to the same invariant equalizer.
Their commutator restricts there without a flatness assumption. -/
theorem descend_commutator_val (x : invariants A B P D) :
    (commutator L₁ L₂ x).val = commutator N₁ N₂ x.val := rfl

variable [Module.Flat A B]

/-- Recovery intertwines the two orders of composition, hence their difference. -/
theorem recover_commutator (x : B ⊗[A] invariants A B P D) :
    recover A B P D (commutator (extend h₁ L₁) (extend h₂ L₂) x) =
      commutator N₁ N₂ (recover A B P D x) := by
  rw [commutator_apply, map_sub, recover_horizontal, recover_horizontal,
    recover_horizontal, recover_horizontal, commutator_apply]

/-- For commuting derivations the B-linear curvature square on the
extension of the invariant module uses the actual recovery map. -/
theorem recover_curvature (hd : Function.Commute d₁ d₂) (he : Function.Commute e₁ e₂) :
    (recover A B P D).toLinearMap.comp
        (AlgebraTensorModule.lTensor B B (curvature L₁ L₂ hd)) =
      (curvature N₁ N₂ he).comp (recover A B P D).toLinearMap := by
  rw [← curvature_extend h₁ h₂ L₁ L₂ hd he]
  exact LinearMap.ext (recover_commutator h₁ h₂ D N₁ N₂ H₁ H₂)

/-- For a supplied coaction, flatness suffices in both directions.
Restriction detects vanishing on invariants, and surjective recovery
propagates vanishing back to the whole B-module. -/
theorem descend_commutator_zero_iff (he : Function.Commute e₁ e₂) :
    commutator L₁ L₂ = 0 ↔ commutator N₁ N₂ = 0 := by
  constructor
  · intro h
    have hz := extend_commutator_zero h₁ h₂ L₁ L₂ he h
    refine LinearMap.ext fun p => ?_
    obtain ⟨x, rfl⟩ := (recover A B P D).surjective p
    rw [← recover_commutator h₁ h₂ D N₁ N₂ H₁ H₂, hz, LinearMap.zero_apply, map_zero,
      LinearMap.zero_apply]
  · intro h
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [descend_commutator_val, h]
    rfl

theorem descend_commute_iff (he : Function.Commute e₁ e₂) :
    Function.Commute (L₁).op (L₂).op ↔ Function.Commute N₁.op N₂.op := by
  rw [← commutator_eq_zero_iff, ← commutator_eq_zero_iff]
  exact descend_commutator_zero_iff h₁ h₂ D N₁ N₂ H₁ H₂ he

end Descend

end
end GLCAmitsurConnection
