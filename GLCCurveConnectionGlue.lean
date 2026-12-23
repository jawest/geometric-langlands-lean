import GLCCurveModuleGlue
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Gluing ordinary connections on a supplied affine module

On D(r) use Aᵣ ⊗ M with its canonical descent identifications. Transport
local values to Ω[Aᵣ/k] ⊗[A] M before comparing them on double localizations.
No freeness hypothesis is needed once a reference connection is given.
-/

open TensorProduct KaehlerDifferential GLCCurveModuleGlue
namespace GLCCurveConnectionGlue
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]
  (M : Type v) [AddCommGroup M] [Module A M]

def Leibniz (D₀ : M →+ (Ω[A⁄k] ⊗[A] M)) : Prop :=
  ∀ a m, D₀ (a • m) = a • D₀ m + D k A a ⊗ₜ[A] m

section Chart
variable (B : Type u) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
def forms :
    (Ω[A⁄k] ⊗[A] M) →ₗ[A] (Ω[B⁄k] ⊗[A] M) :=
  AlgebraTensorModule.rTensor A M (KaehlerDifferential.map k k A B)

instance forms_local (S : Submonoid A) [IsLocalization S B] :
    IsLocalizedModule S (forms k A M B) := by
  unfold forms
  infer_instance

local notation "L" => (B ⊗[A] M)
local notation "T" => (Ω[B⁄k] ⊗[B] L)
local notation "cancel" => AlgebraTensorModule.cancelBaseChange A B B (Ω[B⁄k]) M

def onGenerators (E : L →+ T) : M →+ (Ω[B⁄k] ⊗[A] M) :=
  (cancel).toLinearMap.toAddMonoidHom.comp
    (E.comp (TensorProduct.mk A B M 1).toAddMonoidHom)

theorem onGenerators_rule (E : L →+ T) (hE : Leibniz k B L E) (a : A) (m : M) :
    onGenerators k A M B E (a • m) =
      a • onGenerators k A M B E m + D k B (algebraMap A B a) ⊗ₜ[A] m := by
  change cancel (E ((1 : B) ⊗ₜ[A] (a • m))) =
    a • cancel (E ((1 : B) ⊗ₜ[A] m)) + _
  have h : (1 : B) ⊗ₜ[A] (a • m) =
      (algebraMap A B a) • ((1 : B) ⊗ₜ[A] m) := by
    rw [IsScalarTower.algebraMap_smul, tmul_smul]
  rw [h, hE, map_add, map_smul, IsScalarTower.algebraMap_smul,
    AlgebraTensorModule.cancelBaseChange_tmul, one_smul]

/-- Values on the original module determine every local value by Leibniz. -/
theorem pure (E : L →+ T) (hE : Leibniz k B L E) (b : B) (m : M) :
    cancel (E (b ⊗ₜ[A] m)) =
      b • onGenerators k A M B E m + D k B b ⊗ₜ[A] m := by
  have h : b ⊗ₜ[A] m = b • ((1 : B) ⊗ₜ[A] m) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h, hE, map_add, map_smul, AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
  rfl

variable {P : Type*} [AddCommGroup P] [Module B P]

/-- Express an operator supplied on a separate chart module in the canonical
frame of the descended module. No horizontality of the identification is assumed. -/
def reframe (e : L ≃ₗ[B] P) (F : P →+ (Ω[B⁄k] ⊗[B] P)) : L →+ T :=
  (TensorProduct.map (LinearMap.id : Ω[B⁄k] →ₗ[B] Ω[B⁄k]) e.symm.toLinearMap).toAddMonoidHom.comp
    (F.comp e.toLinearMap.toAddMonoidHom)

omit [Algebra k A] [IsScalarTower k A B] in
theorem reframe_rule (e : L ≃ₗ[B] P) (F : P →+ (Ω[B⁄k] ⊗[B] P))
    (hF : Leibniz k B P F) : Leibniz k B L (reframe k A M B e F) := by
  intro b x
  let t := TensorProduct.map (LinearMap.id : Ω[B⁄k] →ₗ[B] Ω[B⁄k]) e.symm.toLinearMap
  change t (F (e (b • x))) = b • t (F (e x)) + _
  rw [e.map_smul, hF, map_add, map_smul]
  simp only [t, TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

end Chart

variable {k A M}
variable {s : Set A} [Finite s]
variable (B : s → Type u) [∀ r, CommRing (B r)] [∀ r, Algebra k (B r)]
  [∀ r, Algebra A (B r)] [∀ r, IsScalarTower k A (B r)]
  [∀ r : s, IsLocalization (.powers r.val) (B r)]
local notation "π₁" => (fun r : s => forms k A M (B r))

variable (D₀ : M →+ (Ω[A⁄k] ⊗[A] M)) (h₀ : Leibniz k A M D₀)
  (E : ∀ r : s, (B r ⊗[A] M) →+
    (Ω[B r⁄k] ⊗[B r] (B r ⊗[A] M)))
  (hE : ∀ r, Leibniz k (B r) (B r ⊗[A] M) (E r))

/-- The local connection minus the restricted reference is linear. -/
def difference (r : s) (h₀ : Leibniz k A M D₀) (hE : ∀ r, Leibniz k (B r) (B r ⊗[A] M) (E r)) :
    M →ₗ[A] (Ω[B r⁄k] ⊗[A] M) where
  toFun m := onGenerators k A M (B r) (E r) m - forms k A M (B r) (D₀ m)
  map_add' m n := by rw [map_add, map_add, map_add, add_sub_add_comm]
  map_smul' a m := by
    rw [onGenerators_rule k A M _ _ (hE r), h₀, map_add, map_smul, RingHom.id_apply]
    have h : forms k A M (B r) (D k A a ⊗ₜ[A] m) =
        D k (B r) (algebraMap A (B r) a) ⊗ₜ[A] m := by
      change KaehlerDifferential.map k k A (B r) (D k A a) ⊗ₜ[A] m = _
      rw [map_D]
    rw [h, add_sub_add_right_eq_sub, smul_sub]

include h₀ hE in
theorem glue_connection (hs : Ideal.span s = ⊤)
    (h : ∀ m, Matches π₁ (fun r => onGenerators k A M (B r) (E r) m)) :
    ∃! v : M →ₗ[A] (Ω[A⁄k] ⊗[A] M),
      Leibniz k A M (D₀ + v.toAddMonoidHom) ∧
      ∀ (r : s) (b : B r) (m : M),
        AlgebraTensorModule.cancelBaseChange A (B r) (B r) (Ω[B r⁄k]) M
          (E r (b ⊗ₜ[A] m)) =
        b • forms k A M (B r) (D₀ m + v m) + D k (B r) b ⊗ₜ[A] m := by
  let u := fun r : s => difference B D₀ E r h₀ hE
  have hu : ∀ m, Matches π₁ (fun r => u r m) :=
    fun m => matches_sub π₁ (h m) (matches_image π₁ (D₀ m))
  obtain ⟨v,hv,huniq⟩ := glue_hom π₁ hs u hu
  refine ⟨v, ⟨?_,?_⟩, ?_⟩
  · intro a m
    change D₀ (a • m) + v (a • m) = a • (D₀ m + v m) + _
    rw [h₀, map_smul, smul_add, add_right_comm]
  · intro r b m
    have heq : forms k A M (B r) (v m) =
        onGenerators k A M (B r) (E r) m - forms k A M (B r) (D₀ m) :=
      LinearMap.congr_fun (hv r) m
    rw [pure k A M _ _ (hE r), map_add, heq, ← add_sub_assoc, add_sub_cancel_left]
  · rintro w ⟨_,hw⟩
    apply huniq
    intro r
    apply LinearMap.ext
    intro m
    have eq := hw r 1 m
    rw [pure k A M _ _ (hE r), add_left_inj, one_smul, one_smul, map_add] at eq
    change forms k A M (B r) (w m) = onGenerators k A M (B r) (E r) m - _
    rw [eq, add_sub_cancel_left]

include h₀ in
/-- Effective descent for a prescribed bundle, with independent local
identifications e. The resulting additive operator itself is unique.
The reference is used for existence, not for the compatibility test. -/
theorem effective_connection {P : s → Type*} [∀ r, AddCommGroup (P r)]
    [∀ r, Module (B r) (P r)] (hs : Ideal.span s = ⊤)
    (e : ∀ r, (B r ⊗[A] M) ≃ₗ[B r] P r)
    (F : ∀ r, P r →+ (Ω[B r⁄k] ⊗[B r] P r)) (hF : ∀ r, Leibniz k (B r) (P r) (F r))
    (h : ∀ m, Matches π₁ (fun r => onGenerators k A M (B r)
      (reframe k A M (B r) (e r) (F r)) m)) :
    ∃! op : M →+ (Ω[A⁄k] ⊗[A] M), Leibniz k A M op ∧
      ∀ (r : s) (b : B r) (m : M),
        AlgebraTensorModule.cancelBaseChange A (B r) (B r) (Ω[B r⁄k]) M
          (reframe k A M (B r) (e r) (F r) (b ⊗ₜ[A] m)) =
        b • forms k A M (B r) (op m) + D k (B r) b ⊗ₜ[A] m := by
  let E' := fun r => reframe k A M (B r) (e r) (F r)
  have he : ∀ r, Leibniz k (B r) (B r ⊗[A] M) (E' r) :=
    fun r => reframe_rule k A M (B r) (e r) (F r) (hF r)
  obtain ⟨v,⟨hv,hv'⟩,_⟩ := glue_connection B D₀ h₀ E' he hs h
  refine ⟨D₀ + v.toAddMonoidHom, ⟨hv,hv'⟩, ?_⟩
  rintro C ⟨_,hC⟩
  apply AddMonoidHom.ext
  intro m
  apply Module.eq_of_isLocalized_span s hs _ π₁
  intro r
  have eq := (hC r 1 m).symm.trans (hv' r 1 m)
  rw [add_left_inj, one_smul, one_smul] at eq
  exact eq

end
end GLCCurveConnectionGlue
