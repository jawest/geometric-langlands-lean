import GLCCurvePairwiseConnection

/-!
# Horizontal transitions imply matching of connection values

Write the Kähler forms of a localization in base coordinates. In these
coordinates the overlap connection is the tensor product of the differential
on the first ring and the chart connection on the second factor.
-/

open TensorProduct KaehlerDifferential GLCCurveModuleGlue GLCCurveConnectionGlue
namespace GLCCurvePairwise
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 110000

section Forms
variable (k A B : Type u) [CommRing k] [CommRing A] [CommRing B] [Algebra k A]
  [Algebra k B] [Algebra A B] [IsScalarTower k A B] [Algebra.FormallyEtale A B]
  (P : Type v) [AddCommGroup P] [Module A P] [Module B P] [IsScalarTower A B P]

def baseForms : (Ω[B⁄k] ⊗[B] P) ≃ₗ[A] (Ω[A⁄k] ⊗[A] P) :=
  (((TensorProduct.comm B _ P).trans
    ((TensorProduct.congr (LinearEquiv.refl B P)
      (tensorKaehlerEquivOfFormallyEtale k A B).symm).trans
      (AlgebraTensorModule.cancelBaseChange A B B P (Ω[A⁄k])))).restrictScalars A).trans
    (TensorProduct.comm A P _)

theorem baseForms_map (ω : Ω[A⁄k]) (p : P) :
    baseForms k A B P (KaehlerDifferential.map k k A B ω ⊗ₜ[B] p) = ω ⊗ₜ[A] p := by
  have h : KaehlerDifferential.map k k A B ω =
      tensorKaehlerEquivOfFormallyEtale k A B (1 ⊗ₜ[A] ω) := by
    rw [tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, one_smul]
  simp only [h, baseForms, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    TensorProduct.comm_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    LinearEquiv.symm_apply_apply, AlgebraTensorModule.cancelBaseChange_tmul, one_smul]

def inBase (C : P →+ (Ω[B⁄k] ⊗[B] P)) : P →+ (Ω[A⁄k] ⊗[A] P) :=
  (baseForms k A B P).toLinearMap.toAddMonoidHom.comp C

theorem inBase_rule (C : P →+ (Ω[B⁄k] ⊗[B] P)) (h : Leibniz k B P C) :
    Leibniz k A P (inBase k A B P C) := by
  intro a x
  change baseForms k A B P (C (a • x)) = a • baseForms k A B P (C x) + _
  rw [← IsScalarTower.algebraMap_smul B a x, h, map_add,
    IsScalarTower.algebraMap_smul, map_smul, ← map_D k k A B, baseForms_map]

def ringD : B →+ (Ω[A⁄k] ⊗[A] B) :=
  inBase k A B B ((TensorProduct.rid B (Ω[B⁄k])).symm.toLinearMap.toAddMonoidHom.comp
    (D k B).toLinearMap.toAddMonoidHom)

theorem ringD_rule : Leibniz k A B (ringD k A B) := by
  apply inBase_rule
  intro a b
  apply (TensorProduct.rid B (Ω[B⁄k])).injective
  simp [smul_eq_mul, Derivation.leibniz]

theorem ringD_one : ringD k A B 1 = 0 := by
  simp [ringD, inBase, Derivation.map_one_eq_zero]

end Forms

section Tensor
variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  {P : Type v} [AddCommGroup P] [Module A P]
  {Q : Type w} [AddCommGroup Q] [Module A Q]
  (C : P →+ (Ω[A⁄k] ⊗[A] P)) (E : Q →+ (Ω[A⁄k] ⊗[A] Q))

def productRule : P →+ Q →+ (Ω[A⁄k] ⊗[A] (P ⊗[A] Q)) where
  toFun x := {
    toFun y := (TensorProduct.assoc A _ _ _) (C x ⊗ₜ[A] y) +
      (TensorProduct.leftComm A _ _ _) (x ⊗ₜ[A] E y)
    map_zero' := by simp only [map_zero, tmul_zero, add_zero]
    map_add' y z := by simp only [tmul_add, map_add, add_add_add_comm] }
  map_zero' := by
    apply AddMonoidHom.ext
    intro z
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.zero_apply,
      map_zero, zero_tmul, add_zero]
  map_add' x y := by
    apply AddMonoidHom.ext
    intro z
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply, map_add,
      add_tmul, add_add_add_comm]

def tensorConnection (hc : Leibniz k A P C) (he : Leibniz k A Q E) :
    (P ⊗[A] Q) →+ (Ω[A⁄k] ⊗[A] (P ⊗[A] Q)) :=
  TensorProduct.liftAddHom (productRule C E) (by
    intro a x y
    change (TensorProduct.assoc A _ _ _) (C (a • x) ⊗ₜ[A] y) +
        (TensorProduct.leftComm A _ _ _) ((a • x) ⊗ₜ[A] E y) =
      (TensorProduct.assoc A _ _ _) (C x ⊗ₜ[A] (a • y)) +
        (TensorProduct.leftComm A _ _ _) (x ⊗ₜ[A] E (a • y))
    rw [hc, he, add_tmul, tmul_add, map_add, map_add,
      TensorProduct.assoc_tmul, TensorProduct.leftComm_tmul, tmul_smul, tmul_smul,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      add_assoc, add_comm (D k A a ⊗ₜ[A] (x ⊗ₜ[A] y))])

theorem tensorConnection_tmul (hc : Leibniz k A P C) (he : Leibniz k A Q E) (x : P) (y : Q) :
    tensorConnection C E hc he (x ⊗ₜ[A] y) =
      (TensorProduct.assoc A _ _ _) (C x ⊗ₜ[A] y) +
      (TensorProduct.leftComm A _ _ _) (x ⊗ₜ[A] E y) := rfl

theorem tensorConnection_rule (hc : Leibniz k A P C) (he : Leibniz k A Q E) :
    Leibniz k A (P ⊗[A] Q) (tensorConnection C E hc he) := by
  intro a t
  induction t using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero, tmul_zero, add_zero]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add, tmul_add, add_add_add_comm]
  | tmul x y =>
    rw [TensorProduct.smul_tmul', tensorConnection_tmul, tensorConnection_tmul, hc,
      add_tmul, map_add, TensorProduct.assoc_tmul, ← TensorProduct.smul_tmul',
      ← TensorProduct.smul_tmul', map_smul, map_smul, smul_add, add_right_comm]

end Tensor

open GLCCurvePrincipalAdapter
variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  {s : Set A} [Finite s] (R : s → Type u) [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
  [∀ i : s, IsLocalization (.powers i.val) (R i)]
  [∀ i, Algebra k (R i)] [∀ i, IsScalarTower k A (R i)]
  (M : s → Type w) [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]
  [∀ i, Module (R i) (M i)] [∀ i, IsScalarTower A (R i) (M i)]
  (T : Transitions A R M)
  (F : ∀ i, M i →+ (Ω[R i⁄k] ⊗[R i] M i)) (hF : ∀ i, Leibniz k (R i) (M i) (F i))
local notation "I" => GLCAmitsurCoaction.invariants A (Sections R) (Pack M) (datum A R M T)

omit [Finite s] in
theorem etaleChart (i : s) : Algebra.FormallyEtale A (R i) :=
  Algebra.FormallyEtale.of_isLocalization (.powers i.val)
attribute [local instance] etaleChart

-- The second localization is on the other chart module itself.
omit [Finite s] [∀ i, Module (R i) (M i)] [∀ i, IsScalarTower A (R i) (M i)] in
theorem overlap_local (i j : s) :
    IsLocalizedModule (.powers i.val) (TensorProduct.mk A (R i) (M j) 1) := by
  infer_instance

def twice (hF : ∀ i, Leibniz k (R i) (M i) (F i)) (i j : s) :
    (R i ⊗[A] M j) →+ (Ω[A⁄k] ⊗[A] (R i ⊗[A] M j)) :=
  tensorConnection _ _ (ringD_rule k A (R i)) (inBase_rule k A (R j) (M j) (F j) (hF j))

omit [Finite s] in
include hF in
theorem twice_rule (i j : s) : Leibniz k A (R i ⊗[A] M j) (twice R M F hF i j) :=
  tensorConnection_rule _ _ _ _

/-- The supplied transition intertwines the two tensor connections on every
overlap element. This test makes no reference to the invariant module. -/
def HorizontalTransitions (hF : ∀ i, Leibniz k (R i) (M i) (F i)) : Prop :=
  ∀ i j, Horizontal (twice R M F hF i j) (twice R M F hF j i) (T.map i j).toLinearMap

variable (k) in
def enter (i j : s) : (Ω[A⁄k] ⊗[A] M j) →ₗ[A] (Ω[A⁄k] ⊗[A] (R i ⊗[A] M j)) :=
  (TensorProduct.comm A _ _).toLinearMap.comp
    ((AlgebraTensorModule.rTensor A (Ω[A⁄k]) (TensorProduct.mk A (R i) (M j) 1)).comp
      (TensorProduct.comm A _ _).toLinearMap)

variable (k) in
omit [Finite s] [∀ i, IsScalarTower k A (R i)] [∀ i, IsScalarTower A (R i) (M i)]
  [∀ i, Algebra k (R i)] [∀ i, Module (R i) (M i)] in
theorem enter_local (i j : s) : IsLocalizedModule (.powers i.val) (enter k R M i j) := by
  unfold enter
  infer_instance

attribute [local instance] enter_local

omit [Finite s] in
include hF in
theorem twice_one (i j : s) (m : M j) :
    twice R M F hF i j (1 ⊗ₜ[A] m) =
      enter k R M i j (baseForms k A (R j) (M j) (F j m)) := by
  rw [twice, tensorConnection_tmul, ringD_one, zero_tmul, map_zero, zero_add]
  change TensorProduct.leftComm A _ _ _ ((1 : R i) ⊗ₜ[A]
    baseForms k A (R j) (M j) (F j m)) = _
  generalize baseForms k A (R j) (M j) (F j m) = y
  induction y using TensorProduct.induction_on with
  | zero => rw [tmul_zero, map_zero, map_zero]
  | add a b ha hb => rw [tmul_add, map_add, ha, hb, map_add]
  | tmul a b => rfl

variable (k) in
def readChart (j : s) : (Ω[R j⁄k] ⊗[A] I) ≃ₗ[A] (Ω[A⁄k] ⊗[A] M j) :=
  ((readForm k (chart R M T j)).symm.restrictScalars A).trans
    (baseForms k A (R j) (M j))

variable (k) in
def double (i j : s) : (Ω[R j⁄k] ⊗[A] I) →ₗ[A] (Ω[A⁄k] ⊗[A] (R i ⊗[A] M j)) :=
  (enter k R M i j).comp (readChart k R M T j).toLinearMap

variable (k) in
theorem double_local (i j : s) : IsLocalizedModule (.powers i.val) (double k R M T i j) := by
  unfold double
  infer_instance

attribute [local instance] double_local

theorem double_forms (i j : s) (ω : Ω[A⁄k]) (m : I) :
    double k R M T i j (forms k A I (R j) (ω ⊗ₜ[A] m)) =
      ω ⊗ₜ[A] ((1 : R i) ⊗ₜ[A] m.val j) := by
  have h : readForm k (chart R M T j)
      (KaehlerDifferential.map k k A (R j) ω ⊗ₜ[R j] m.val j) =
      forms k A I (R j) (ω ⊗ₜ[A] m) := by
    have hm := chart_tmul R M T j 1 m
    rw [one_smul] at hm
    rw [← hm, readForm, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      LinearEquiv.symm_apply_apply, LinearEquiv.refl_apply,
      AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
    rfl
  rw [← h, double, LinearMap.comp_apply, LinearEquiv.coe_coe, readChart,
    LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    LinearEquiv.symm_apply_apply, baseForms_map]
  rfl

/-- The iterated localization map used by Matches becomes the original
transition (from i to j) after identifying both differential targets. -/
theorem double_transition (i j : s) (x : Ω[R i⁄k] ⊗[A] I) :
    IsLocalizedModule.iso (.powers i.val) (double k R M T i j)
      (IsLocalizedModule.map (.powers i.val) (forms k A I (R i))
        (LocalizedModule.mkLinearMap (.powers i.val) (Ω[R j⁄k] ⊗[A] I))
        (forms k A I (R j)) x) =
      (T.map j i).toLinearMap.lTensor (Ω[A⁄k]) (double k R M T j i x) := by
  let g := LocalizedModule.mkLinearMap (.powers i.val) (Ω[R j⁄k] ⊗[A] I)
  let l := (IsLocalizedModule.iso (.powers i.val) (double k R M T i j)).toLinearMap.comp
    (IsLocalizedModule.map (.powers i.val) (forms k A I (R i)) g (forms k A I (R j)))
  let r := ((T.map j i).toLinearMap.lTensor (Ω[A⁄k])).comp (double k R M T j i)
  suffices e : l = r from LinearMap.congr_fun e x
  apply IsLocalizedModule.linearMap_ext (.powers i.val) (forms k A I (R i)) (double k R M T i j)
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul ω m =>
    have hm := (invariant_iff A R M T m.val).mp m.property j i
    simp only [l, r, LinearMap.comp_apply, LinearEquiv.coe_coe, IsLocalizedModule.map_apply,
      g, LocalizedModule.mkLinearMap_apply, IsLocalizedModule.iso_mk_one, double_forms,
      LinearMap.lTensor_tmul, hm]

include hF in
theorem double_value (i j : s) (m : I) :
    double k R M T i j (onGenerators k A I (R j)
      (reframe k A I (R j) (chart R M T j) (F j)) m) =
      twice R M F hF i j (1 ⊗ₜ[A] m.val j) := by
  change enter k R M i j (baseForms k A (R j) (M j)
    ((readForm k (chart R M T j)).symm
      (readForm k (chart R M T j) (F j (chart R M T j (1 ⊗ₜ[A] m)))))) = _
  rw [LinearEquiv.symm_apply_apply, chart_tmul, one_smul, twice_one]

include hF in
theorem matches_of_horizontal (h : HorizontalTransitions R M T F hF) (m : I) :
    GLCCurveModuleGlue.Matches (A := A) (M := Ω[A⁄k] ⊗[A] I) (N := fun i : s => Ω[R i⁄k] ⊗[A] I)
      (fun i : s => forms k A I (R i))
      (fun i => onGenerators k A I (R i) (reframe k A I (R i) (chart R M T i) (F i)) m) := by
  intro i j
  apply (IsLocalizedModule.iso (.powers i.val) (double k R M T i j)).injective
  rw [double_transition, LocalizedModule.mkLinearMap_apply, IsLocalizedModule.iso_mk_one,
    double_value R M T F hF, double_value R M T F hF, ← h j i, LinearEquiv.coe_coe,
    (invariant_iff A R M T m.val).mp m.property j i]

/-- Ordinary affine descent with horizontal transition maps as the only
differential compatibility input. -/
theorem effective_horizontal [∀ i, Module.Finite (R i) (M i)]
    [∀ i, Module.Projective (R i) (M i)] (hs : Ideal.span s = ⊤)
    (h : HorizontalTransitions R M T F hF) :
    ∃! C, Leibniz k A I C ∧ ∀ i, Restricts C (chart R M T i) (F i) :=
  connection R M T hs F hF (matches_of_horizontal R M T F hF h)

end
end GLCCurvePairwise
