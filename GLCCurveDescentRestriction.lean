import GLCCurveDescentFunctor
import Mathlib.RingTheory.LocalProperties.Exactness

/-!
# Canonical restriction of a finite projective connection

Restriction uses the actual Kähler maps, and swapping localization factors
gives the horizontal transitions. The global comparison is the tuple of
the maps m ↦ 1 ⊗ m.
-/

open TensorProduct CategoryTheory GLCCurveConnectionGlue GLCCurvePairwise
open KaehlerDifferential
namespace GLCCurveDescent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
section Operators
variable {P Q : Type u} [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]
  {C : P →+ (Ω[A⁄k] ⊗[A] P)} {H : Q →+ (Ω[A⁄k] ⊗[A] Q)}

def linearDefect (f : P →ₗ[A] Q) (hc : Leibniz k A P C) (hh : Leibniz k A Q H) :
    P →ₗ[A] (Ω[A⁄k] ⊗[A] Q) where
  toFun x := defect C H f x
  map_add' := map_add (defect C H f)
  map_smul' := defect_smul C H f hc hh

theorem inverse_horizontal (e : P ≃ₗ[A] Q) (h : Horizontal C H e.toLinearMap) :
    Horizontal H C e.symm.toLinearMap := by
  intro t
  obtain ⟨x,rfl⟩ := e.surjective t
  change C (e.symm (e x)) = e.symm.toLinearMap.lTensor (Ω[A⁄k]) (H (e.toLinearMap x))
  rw [LinearEquiv.symm_apply_apply, h]
  generalize C x = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ← ha, ← hb]
  | tmul a b =>
    change _ = a ⊗ₜ[A] e.symm (e b)
    rw [LinearEquiv.symm_apply_apply]
theorem test_twice (f : P →ₗ[A] Q) (hc : Leibniz k A P C) (hh : Leibniz k A Q H)
    {U V S T : Type u} [AddCommGroup U] [Module A U] [AddCommGroup V] [Module A V]
    [AddCommGroup S] [Module A S] [AddCommGroup T] [Module A T]
    (r t : Submonoid A) (u : U →ₗ[A] P) (v : V →ₗ[A] U)
    (a : S →ₗ[A] (Ω[A⁄k] ⊗[A] Q)) (b : T →ₗ[A] (Ω[A⁄k] ⊗[A] Q))
    [IsLocalizedModule r u] [IsLocalizedModule t v] [IsLocalizedModule r a] [IsLocalizedModule t b]
    (h : ∀ x, H (f (u (v x))) = f.lTensor (Ω[A⁄k]) (C (u (v x)))) :
    Horizontal C H f := by
  suffices hd : linearDefect f hc hh = 0 from
    (horizontal_iff_zero C H f).mpr (fun x => LinearMap.congr_fun hd x)
  apply IsLocalizedModule.linearMap_ext r u a
  apply IsLocalizedModule.linearMap_ext t v b
  apply LinearMap.ext
  intro x
  exact sub_eq_zero.mpr (h x)

end Operators

section Scalar
variable (B : Type u) [CommRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
  (X : Global k A)
local notation "cancel" => AlgebraTensorModule.cancelBaseChange A B B (Ω[B⁄k]) X.M

def localTerms : B →+ X.M →+ (Ω[B⁄k] ⊗[A] X.M) where
  toFun b := {
    toFun x := b • forms k A X.M B (X.op x) + D k B b ⊗ₜ[A] x
    map_zero' := by simp
    map_add' x y := by simp only [map_add, smul_add, tmul_add, add_add_add_comm] }
  map_zero' := by ext; simp
  map_add' a b := by
    apply AddMonoidHom.ext
    intro x
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply,
      add_smul, map_add, add_tmul, add_add_add_comm]

def localOp : (B ⊗[A] X.M) →+ (Ω[B⁄k] ⊗[B] (B ⊗[A] X.M)) :=
  (cancel).symm.toLinearMap.toAddMonoidHom.comp (TensorProduct.liftAddHom (localTerms B X) (by
    intro a b x
    change (a • b) • forms k A X.M B (X.op x) + D k B (a • b) ⊗ₜ[A] x =
      b • forms k A X.M B (X.op (a • x)) + D k B b ⊗ₜ[A] (a • x)
    have hd : forms k A X.M B (D k A a ⊗ₜ[A] x) =
        D k B (algebraMap A B a) ⊗ₜ[A] x := by
      change KaehlerDifferential.map k k A B (D k A a) ⊗ₜ[A] x = _
      rw [map_D]
    rw [X.rule, map_add, map_smul (forms k A X.M B), hd, Algebra.smul_def a b, Derivation.leibniz,
      add_tmul, smul_add, IsScalarTower.algebraMap_smul, mul_smul,
      IsScalarTower.algebraMap_smul, smul_comm a b, tmul_smul, ← TensorProduct.smul_tmul',
      ← TensorProduct.smul_tmul', add_comm (a • _), ← add_assoc]))

theorem localOp_tmul (b : B) (x : X.M) :
    cancel (localOp B X (b ⊗ₜ[A] x)) =
      b • forms k A X.M B (X.op x) + D k B b ⊗ₜ[A] x :=
  LinearEquiv.apply_symm_apply cancel _

theorem localRule : Leibniz k B (B ⊗[A] X.M) (localOp B X) := by
  intro b t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add, tmul_add, add_add_add_comm]
  | tmul c m =>
    apply (cancel).injective
    rw [TensorProduct.smul_tmul', smul_eq_mul, localOp_tmul, map_add, map_smul, localOp_tmul,
      AlgebraTensorModule.cancelBaseChange_tmul, Derivation.leibniz, add_tmul, mul_smul,
      smul_add, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', add_assoc]

theorem localOp_one (m : X.M) :
    localOp B X (1 ⊗ₜ[A] m) = (cancel).symm (forms k A X.M B (X.op m)) := by
  apply (cancel).injective
  rw [localOp_tmul, LinearEquiv.apply_symm_apply, one_smul, Derivation.map_one_eq_zero,
    zero_tmul, add_zero]

end Scalar

variable {s : Set A} (R : s → Type u) [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
  [∀ i : s, IsLocalization (.powers i.val) (R i)] [∀ i, Algebra k (R i)]
  [∀ i, IsScalarTower k A (R i)] (X : Global k A)

abbrev Loc (i : s) := R i ⊗[A] X.M

def swap : Transitions A R (Loc R X) where
  map i j := TensorProduct.leftComm A (R i) (R j) X.M
  left i j b x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, map_add]
    | tmul a z =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [tmul_add, smul_add, map_add, hx, hy, map_add, map_add]
      | tmul c m => rw [TensorProduct.smul_tmul', TensorProduct.leftComm_tmul,
          TensorProduct.leftComm_tmul, side, LinearMap.lTensor_tmul]; rfl
  right i j b x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]
    | tmul a z =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy, map_add, smul_add]
      | tmul c m =>
        change TensorProduct.leftComm A _ _ _ (a ⊗ₜ[A] (b • (c ⊗ₜ[A] m))) = _
        rw [TensorProduct.smul_tmul', TensorProduct.leftComm_tmul,
          TensorProduct.leftComm_tmul, TensorProduct.smul_tmul']
  diagonal i x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    | tmul a z =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy, map_add]
      | tmul c m =>
        rw [TensorProduct.leftComm_tmul, GLCAmitsurCoaction.counit_tmul,
          GLCAmitsurCoaction.counit_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
          smul_eq_mul, smul_eq_mul, mul_comm]
  cocycle i j l x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a z =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
      | tmul b w =>
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
        | tmul c m => rfl

attribute [local instance] etaleChart enter_local
local notation "ops" => (fun i => localOp (R i) X)
local notation "rules" => (fun i => localRule (R i) X)
local notation "W" => Ω[A⁄k]

theorem swap_horizontal : HorizontalTransitions R (Loc R X) (swap R X) ops rules := by
  intro i j
  let g := ((swap R X).map i j).toLinearMap
  let e := TensorProduct.congr (LinearEquiv.refl A W) ((swap R X).map i j)
  refine test_twice (P := R i ⊗[A] Loc R X j) (Q := R j ⊗[A] Loc R X i)
    (U := Loc R X j) (V := X.M) (S := W ⊗[A] Loc R X j) (T := W ⊗[A] Loc R X i)
    (C := twice R (Loc R X) ops rules i j) (H := twice R (Loc R X) ops rules j i)
    (k := k) (A := A) g (twice_rule R (Loc R X) ops rules i j)
    (twice_rule R (Loc R X) ops rules j i) (.powers i.val) (.powers j.val)
    (TensorProduct.mk A (R i) (Loc R X j) 1) (TensorProduct.mk A (R j) X.M 1)
    (e.toLinearMap.comp (enter k R (Loc R X) i j)) (enter k R (Loc R X) j i) ?_
  intro m
  change twice R (Loc R X) ops rules j i ((1 : R j) ⊗ₜ[A] ((1 : R i) ⊗ₜ[A] m)) =
    g.lTensor W (twice R (Loc R X) ops rules i j ((1 : R i) ⊗ₜ[A] ((1 : R j) ⊗ₜ[A] m)))
  rw [twice_one, twice_one, localOp_one, localOp_one]
  generalize X.op m = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul ω x =>
    simp only [forms, AlgebraTensorModule.rTensor_tmul,
      AlgebraTensorModule.cancelBaseChange_symm_tmul, baseForms_map]
    rfl

def restrictObj : Charts k R where
  M := Loc R X
  T := swap R X
  op := ops
  rule := rules
  hor := swap_horizontal R X

variable [Finite s] (hs : Ideal.span s = ⊤)

def tuple : X.M →ₗ[A] Fixed (restrictObj R X) where
  toFun m := ⟨fun i => (1 : R i) ⊗ₜ[A] m, by
    apply (invariant_iff A R _ _ _).mpr
    intro i j
    rfl⟩
  map_add' a b := Subtype.ext <| funext fun _ => tmul_add _ _ _
  map_smul' a b := Subtype.ext <| funext fun _ => tmul_smul _ _ _

def projection (i : s) : Fixed (restrictObj R X) →ₗ[A] Loc R X i :=
  ((patch (restrictObj R X) i).restrictScalars A).toLinearMap.comp
    (TensorProduct.mk A (R i) (Fixed (restrictObj R X)) 1)

theorem projection_local (i : s) :
    IsLocalizedModule (.powers i.val) (projection R X i) := by
  unfold projection
  infer_instance

attribute [local instance] projection_local

theorem projection_tuple (i : s) (m : X.M) :
    projection R X i (tuple R X m) = 1 ⊗ₜ[A] m := by
  change patch (restrictObj R X) i (1 ⊗ₜ[A] tuple R X m) = _
  rw [project]
  rfl

include hs in
theorem tuple_bijective : Function.Bijective (tuple R X) := by
  apply bijective_of_isLocalized_span s hs (Loc R X)
    (fun i => TensorProduct.mk A (R i) X.M 1) (Loc R X) (projection R X)
  intro i
  have h : IsLocalizedModule.map (.powers i.val) (TensorProduct.mk A (R i) X.M 1)
      (projection R X i) (tuple R X) = LinearMap.id := by
    apply IsLocalizedModule.linearMap_ext (.powers i.val) (TensorProduct.mk A (R i) X.M 1)
      (TensorProduct.mk A (R i) X.M 1)
    apply LinearMap.ext
    intro m
    rw [LinearMap.comp_apply, IsLocalizedModule.map_apply, projection_tuple]
    rfl
  rw [h]
  exact Function.bijective_id

theorem tuple_horizontal :
    Horizontal X.op (realize hs (restrictObj R X)).op (tuple R X) := by
  let e := fun i : s => LinearEquiv.refl (R i) (Loc R X i)
  have hc (i : s) : Restricts X.op (e i) (localOp (R i) X) := by
    intro m
    change readForm k (e i) (localOp (R i) X (1 ⊗ₜ[A] m)) = _
    rw [localOp_one]
    generalize forms k A X.M (R i) (X.op m) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul ω x =>
      rw [AlgebraTensorModule.cancelBaseChange_symm_tmul, readForm, LinearEquiv.trans_apply,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply]
      change AlgebraTensorModule.cancelBaseChange A (R i) (R i) (Ω[R i⁄k]) X.M
        (ω ⊗ₜ[R i] (1 ⊗ₜ[A] x)) = _
      rw [AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
  have hg (i : s) : Agrees (tuple R X) (e i) (patch (restrictObj R X) i) LinearMap.id := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul b m =>
      rw [LinearMap.baseChange_tmul, patch, chart_tmul]
      change b ⊗ₜ[A] m = b • ((1 : R i) ⊗ₜ[A] m)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact (horizontal_cover_iff _ _ (tuple R X) R e (patch (restrictObj R X)) _ ops ops hc
    (realize_restrict hs (restrictObj R X)) rules rules hs hg).mpr (fun _ => identity_horizontal)

def tupleIso : X ≅ realize hs (restrictObj R X) := by
  let e := LinearEquiv.ofBijective (tuple R X) (tuple_bijective R X hs)
  let Y := realize hs (restrictObj R X)
  have h : Horizontal Y.op X.op e.symm.toLinearMap :=
    inverse_horizontal e (C := X.op) (H := Y.op) (tuple_horizontal R X hs)
  exact { hom := (⟨tuple R X, tuple_horizontal R X hs⟩ : Arrow X Y)
          inv := (⟨e.symm.toLinearMap,h⟩ : Arrow Y X)
          hom_inv_id := arrow_ext (LinearMap.ext e.symm_apply_apply)
          inv_hom_id := arrow_ext (LinearMap.ext e.apply_symm_apply) }
end
end GLCCurveDescent
