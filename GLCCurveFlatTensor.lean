import GLCCurveIntegrable

/-!
# Tensor connections and the affine restriction comparison

The connection is the balanced sum of the two Leibniz operators. Opposite
mixed wedge terms cancel even when neither module has a chosen basis.
-/
open TensorProduct KaehlerDifferential GLCCurveExterior GLCCurveConnectionGlue
open GLCCurveDescent GLCCurveFlat
namespace GLCCurveFlatTensor
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 120000

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
local notation "W" => Ω[A⁄k]
local notation "V" => (⋀[A]^2 W)
section Coefficients
variable {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  (C : M →+ (Ω[A⁄k] ⊗[A] M)) (E : N →+ (Ω[A⁄k] ⊗[A] N))

def fst (A U : Type u) [CommRing A] [AddCommGroup U] [Module A U]
    {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] :
    N →ₗ[A] (U ⊗[A] M) →ₗ[A] U ⊗[A] (M ⊗[A] N) :=
  (LinearMap.lTensorHom U).comp (TensorProduct.mk A M N).flip

def snd (A U : Type u) [CommRing A] [AddCommGroup U] [Module A U]
    {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] :
    M →ₗ[A] (U ⊗[A] N) →ₗ[A] U ⊗[A] (M ⊗[A] N) :=
  (LinearMap.lTensorHom U).comp (TensorProduct.mk A M N)

theorem fst_tmul {U : Type u} [AddCommGroup U] [Module A U] (y : N) (ω : U) (x : M) :
    fst A U y (ω ⊗ₜ[A] x) = ω ⊗ₜ[A] (x ⊗ₜ[A] y) := rfl

theorem snd_tmul {U : Type u} [AddCommGroup U] [Module A U] (x : M) (ω : U) (y : N) :
    snd A U x (ω ⊗ₜ[A] y) = ω ⊗ₜ[A] (x ⊗ₜ[A] y) := rfl

def terms : M →+ N →+ (W ⊗[A] (M ⊗[A] N)) where
  toFun x := {
    toFun y := fst A W y (C x) + snd A W x (E y)
    map_zero' := by simp
    map_add' a b := by simp only [map_add, LinearMap.add_apply, add_add_add_comm] }
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    simp
  map_add' a b := by
    apply AddMonoidHom.ext
    intro y
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply,
      map_add, LinearMap.add_apply, add_add_add_comm]

variable {C E} (c : Leibniz k A M C) (e : Leibniz k A N E)

def op (c : Leibniz k A M C) (e : Leibniz k A N E) : (M ⊗[A] N) →+ (W ⊗[A] (M ⊗[A] N)) :=
  TensorProduct.liftAddHom (terms C E) (by
    intro a x y
    change fst A W y (C (a • x)) + snd A W (a • x) (E y) =
      fst A W (a • y) (C x) + snd A W x (E (a • y))
    rw [c, e, map_add, map_add, fst_tmul, snd_tmul]
    simp only [map_smul, LinearMap.smul_apply]
    abel)

theorem op_tmul (x : M) (y : N) :
    op c e (x ⊗ₜ[A] y) = fst A W y (C x) + snd A W x (E y) := rfl

theorem rule : Leibniz k A (M ⊗[A] N) (op c e) := by
  intro a t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add, tmul_add, add_add_add_comm]
  | tmul x y =>
    rw [TensorProduct.smul_tmul', op_tmul, c, map_add, fst_tmul, op_tmul]
    simp only [map_smul, LinearMap.smul_apply, smul_add]
    abel

def mixed : ((W ⊗[A] M) ⊗[A] (W ⊗[A] N)) →ₗ[A] V ⊗[A] (M ⊗[A] N) :=
  ((TensorProduct.lift (wedge A)).rTensor (M ⊗[A] N)).comp
    (tensorTensorTensorComm A W M W N).toLinearMap

theorem mixed_tmul (ω η : W) (x : M) (y : N) :
    mixed ((ω ⊗ₜ[A] x) ⊗ₜ[A] (η ⊗ₜ[A] y)) = wedge A ω η ⊗ₜ[A] (x ⊗ₜ[A] y) := rfl

theorem firstD (t : W ⊗[A] M) (y : N) :
    nextD _ (rule c e) (fst A W y t) =
      fst A V y (nextD C c t) - mixed (t ⊗ₜ[A] E y) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, add_tmul]; abel
  | tmul ω x =>
    rw [fst_tmul, extend_tmul, op_tmul, map_add, extend_tmul, map_sub, fst_tmul]
    have h : left ω (fst A W y (C x)) = fst A V y (left ω (C x)) := by
      generalize C x = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul η u => rfl
    have l : left ω (snd A W x (E y)) = mixed ((ω ⊗ₜ[A] x) ⊗ₜ[A] E y) := by
      generalize E y = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, tmul_add, ha, hb]
      | tmul η u => rfl
    rw [h,l]
    abel

theorem secondD (x : M) (t : W ⊗[A] N) :
    nextD _ (rule c e) (snd A W x t) =
      snd A V x (nextD E e t) + mixed (C x ⊗ₜ[A] t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, tmul_add]; abel
  | tmul ω y =>
    rw [snd_tmul, extend_tmul, op_tmul, map_add, extend_tmul, map_sub, snd_tmul]
    have h : left ω (snd A W x (E y)) = snd A V x (left ω (E y)) := by
      generalize E y = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul η u => rfl
    have l : left ω (fst A W y (C x)) = -mixed (C x ⊗ₜ[A] (ω ⊗ₜ[A] y)) := by
      generalize C x = z
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero, zero_tmul]; abel
      | add a b ha hb => simp only [map_add, add_tmul, ha, hb]; abel
      | tmul η u =>
        rw [fst_tmul, left_tmul, mixed_tmul, eq_neg_of_add_eq_zero_left (wedge_swap ω η),
          neg_tmul]
    rw [h,l]
    abel

theorem curvature_tmul (x : M) (y : N) :
    curvature _ (rule c e) (x ⊗ₜ[A] y) =
      fst A V y (curvature C c x) + snd A V x (curvature E e y) := by
  change nextD _ (rule c e) (op c e (x ⊗ₜ[A] y)) =
    fst A V y (nextD C c (C x)) + snd A V x (nextD E e (E y))
  rw [op_tmul, map_add, firstD, secondD]
  abel

theorem flat (h : Flat C c) (j : Flat E e) : Flat _ (rule c e) := by
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | tmul x y => rw [curvature_tmul, h, j, map_zero, map_zero, add_zero]
end Coefficients

def product (X Y : Global k A) : Global k A where
  M := X.M ⊗[A] Y.M
  op := op X.rule Y.rule
  rule := rule X.rule Y.rule

abbrev Objects (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] :=
  (globalFlat k A).FullSubcategory

def tensor (X Y : Objects k A) : Objects k A :=
  ⟨product X.obj Y.obj, flat X.obj.rule Y.obj.rule X.property Y.property⟩

section Change
variable (B : Type u) [CommRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
  (X Y : Global k A)
local notation "U" => Ω[B⁄k]

def compare : (B ⊗[A] (product X Y).M) ≃ₗ[B] (B ⊗[A] X.M) ⊗[B] (B ⊗[A] Y.M) :=
  AlgebraTensorModule.distribBaseChange A B X.M Y.M

omit [Algebra k B] [IsScalarTower k A B] in
theorem compare_tmul (b : B) (x : X.M) (y : Y.M) :
    (compare B X Y).toLinearMap (b ⊗ₜ[A] (x ⊗ₜ[A] y)) =
      (b ⊗ₜ[A] x) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] y) := rfl

theorem horizontal (X Y : Global k A) :
    Horizontal (localOp B (product X Y)) (op (localRule B X) (localRule B Y))
      (compare B X Y).toLinearMap := by
  let f := (compare B X Y).toLinearMap
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul b m =>
    have h : b ⊗ₜ[A] m = b • ((1 : B) ⊗ₜ[A] m) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h, map_smul, rule, localRule, map_add, map_smul, LinearMap.lTensor_tmul]
    refine congrArg₂ (· + ·) (congrArg (b • ·) ?_) rfl
    clear h
    change X.M ⊗[A] Y.M at m
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul x y =>
      change op (localRule B X) (localRule B Y)
        ((compare B X Y).toLinearMap ((1 : B) ⊗ₜ[A] (x ⊗ₜ[A] y))) =
        f.lTensor U (localOp B (product X Y) (1 ⊗ₜ[A] (x ⊗ₜ[A] y)))
      rw [compare_tmul, op_tmul, localOp_one, localOp_one, localOp_one]
      have hxy : (product X Y).op (x ⊗ₜ[A] y) =
          fst A W y (X.op x) + snd A W x (Y.op y) := op_tmul X.rule Y.rule x y
      rw [hxy, map_add, map_add, map_add]
      apply congrArg₂ (· + ·)
      · generalize X.op x = t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | tmul ω m => rfl
      · generalize Y.op y = t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | tmul ω m => rfl

end Change

/-- The comparison for the actual inverse functor, at each member of the cover.
The right-hand operator is formed after restriction, independently on each chart. -/
theorem on_cover {s : Set A} [Finite s] (R : s → Type u) [∀ i, CommRing (R i)]
    [∀ i, Algebra A (R i)] [∀ i : s, IsLocalization (.powers i.val) (R i)]
    [∀ i, Algebra k (R i)] [∀ i, IsScalarTower k A (R i)]
    (hs : Ideal.span s = ⊤) (X Y : Objects k A) (i : s) :
    let F := (integrable k R hs).inverse
    let a := (F.obj X).obj
    let b := (F.obj Y).obj
    let t := (F.obj (tensor X Y)).obj
    Horizontal (t.op i) (op (a.rule i) (b.rule i)) (compare (R i) X.obj Y.obj).toLinearMap ∧
    Horizontal (op (a.rule i) (b.rule i)) (t.op i) (compare (R i) X.obj Y.obj).symm.toLinearMap :=
  ⟨horizontal (R i) X.obj Y.obj, inverse_horizontal _ (horizontal (R i) X.obj Y.obj)⟩

end
end GLCCurveFlatTensor
