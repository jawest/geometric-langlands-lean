import GLCCurveTensorArrow

/-!
# Unit and symmetry for restriction of integrable connections

Use the trivial differential line as unit and the ordinary, unsigned swap.
Each square compares actual maps at one member of the finite principal cover.
-/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue GLCCurveDescent GLCCurveFlat
open CategoryTheory
namespace GLCCurveFlatTensor
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
local notation "W" => Ω[A⁄k]

section Unit
variable (k A)

def trivialOp : A →+ (W ⊗[A] A) where
  toFun a := D k A a ⊗ₜ[A] (1 : A)
  map_zero' := by simp
  map_add' a b := by rw [map_add, add_tmul]

theorem trivial_rule : Leibniz k A A (trivialOp k A) := by
  intro a b
  change D k A (a * b) ⊗ₜ[A] (1 : A) = a • (D k A b ⊗ₜ[A] (1 : A)) + D k A a ⊗ₜ[A] b
  rw [Derivation.leibniz, add_tmul, ← TensorProduct.smul_tmul', TensorProduct.smul_tmul,
    smul_eq_mul, mul_one]

theorem trivial_one : trivialOp k A 1 = 0 := by
  change D k A 1 ⊗ₜ[A] (1 : A) = 0
  rw [Derivation.map_one_eq_zero, zero_tmul]

theorem trivial_flat : Flat (trivialOp k A) (trivial_rule k A) := by
  intro a
  have e : a = a • (1 : A) := by rw [smul_eq_mul, mul_one]
  rw [e, map_smul]
  change a • nextD _ (trivial_rule k A) (trivialOp k A 1) = 0
  rw [trivial_one, map_zero, smul_zero]

def trivialLine : Objects k A :=
  ⟨{ M := A, op := trivialOp k A, rule := trivial_rule k A }, trivial_flat k A⟩
end Unit

section Operators
variable {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  {C : M →+ (Ω[A⁄k] ⊗[A] M)} {E : N →+ (Ω[A⁄k] ⊗[A] N)}
  (c : Leibniz k A M C) (e : Leibniz k A N E)

theorem swap_horizontal :
    Horizontal (op c e) (op e c) (TensorProduct.comm A M N).toLinearMap := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x y =>
    change op e c (y ⊗ₜ[A] x) = _
    rw [op_tmul, op_tmul, map_add, add_comm (fst A W x _)]
    apply congrArg₂ (· + ·)
    · generalize C x = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul ω m => rfl
    · generalize E y = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul ω m => rfl

theorem lid_horizontal :
    Horizontal (op (trivial_rule k A) c) C (TensorProduct.lid A M).toLinearMap := by
  apply inverse_horizontal (TensorProduct.lid A M).symm
  intro m
  change op (trivial_rule k A) c ((1 : A) ⊗ₜ[A] m) = _
  rw [op_tmul, trivial_one, map_zero, zero_add]
  rfl

theorem rid_horizontal :
    Horizontal (op c (trivial_rule k A)) C (TensorProduct.rid A M).toLinearMap :=
  compose_horizontal (swap_horizontal c (trivial_rule k A)) (lid_horizontal c)

end Operators

def leftArrow (X : Objects k A) : tensor (trivialLine k A) X ⟶ X :=
  show GLCCurveDescent.Arrow (tensor (trivialLine k A) X).obj X.obj from
    ⟨(TensorProduct.lid A X.obj.M).toLinearMap, lid_horizontal X.obj.rule⟩

def rightArrow (X : Objects k A) : tensor X (trivialLine k A) ⟶ X :=
  show GLCCurveDescent.Arrow (tensor X (trivialLine k A)).obj X.obj from
    ⟨(TensorProduct.rid A X.obj.M).toLinearMap, rid_horizontal X.obj.rule⟩

def swapArrow (X Y : Objects k A) : tensor X Y ⟶ tensor Y X :=
  show GLCCurveDescent.Arrow (tensor X Y).obj (tensor Y X).obj from
    ⟨(TensorProduct.comm A X.obj.M Y.obj.M).toLinearMap, swap_horizontal X.obj.rule Y.obj.rule⟩

variable (k A) in
theorem unit_horizontal (B : Type u) [CommRing B] [Algebra A B] [Algebra k B]
    [IsScalarTower k A B] :
    Horizontal (localOp B (trivialLine k A).obj) (trivialOp k B)
      (AlgebraTensorModule.rid A B B).toLinearMap := by
  apply inverse_horizontal (AlgebraTensorModule.rid A B B).symm
  intro b
  change localOp B (trivialLine k A).obj (b ⊗ₜ[A] (1 : A)) = _
  have h : b ⊗ₜ[A] (1 : A) = b • ((1 : B) ⊗ₜ[A] (1 : A)) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have h₁ : (trivialLine k A).obj.op (1 : A) = 0 := trivial_one k A
  rw [h, localRule, localOp_one, h₁, map_zero, map_zero, smul_zero, zero_add]
  rfl

variable {s : Set A} [Finite s] (R : s → Type u) [∀ i, CommRing (R i)]
  [∀ i, Algebra A (R i)] [∀ i : s, IsLocalization (.powers i.val) (R i)]
  [∀ i, Algebra k (R i)] [∀ i, IsScalarTower k A (R i)]
  (hs : Ideal.span s = ⊤) (i : s)
local notation "B" => R i

theorem left_square (X : Objects k A) :
    let u := (AlgebraTensorModule.rid A B B).toLinearMap.rTensor (B ⊗[A] X.obj.M)
    (TensorProduct.lid B (B ⊗[A] X.obj.M)).toLinearMap.comp
      (u.comp (compare B (trivialLine k A).obj X.obj).toLinearMap) =
      chartMap R hs i (leftArrow X) := by
  intro u
  rw [chartMap_eq]
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, map_add]
  | tmul b t =>
    change A ⊗[A] X.obj.M at t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a v ha hv => rw [tmul_add, map_add, ha, hv, map_add]
    | tmul a m =>
      change (a • b) • ((1 : B) ⊗ₜ[A] m) = b ⊗ₜ[A] (a • m)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.smul_tmul]

theorem right_square (X : Objects k A) :
    let u := (AlgebraTensorModule.rid A B B).toLinearMap.lTensor (B ⊗[A] X.obj.M)
    (TensorProduct.rid B (B ⊗[A] X.obj.M)).toLinearMap.comp
      (u.comp (compare B X.obj (trivialLine k A).obj).toLinearMap) =
      chartMap R hs i (rightArrow X) := by
  intro u
  rw [chartMap_eq]
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, map_add]
  | tmul b t =>
    change X.obj.M ⊗[A] A at t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a v ha hv => rw [tmul_add, map_add, ha, hv, map_add]
    | tmul m a =>
      change (a • (1 : B)) • (b ⊗ₜ[A] m) = b ⊗ₜ[A] (a • m)
      rw [TensorProduct.smul_tmul', smul_eq_mul, smul_mul_assoc, one_mul,
        TensorProduct.smul_tmul]

theorem symmetry (X Y : Objects k A) :
    (TensorProduct.comm B (B ⊗[A] X.obj.M) (B ⊗[A] Y.obj.M)).toLinearMap.comp
      (compare B X.obj Y.obj).toLinearMap =
    (compare B Y.obj X.obj).toLinearMap.comp (chartMap R hs i (swapArrow X Y)) := by
  rw [chartMap_eq]
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, map_add]
  | tmul b t =>
    change X.obj.M ⊗[A] Y.obj.M at t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a v ha hv => rw [tmul_add, map_add, ha, hv, map_add]
    | tmul x y =>
      change ((1 : B) ⊗ₜ[A] y) ⊗ₜ[B] (b ⊗ₜ[A] x) =
        (b ⊗ₜ[A] y) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] x)
      have h (M : Type u) [AddCommGroup M] [Module A M] (m : M) :
          b ⊗ₜ[A] m = b • ((1 : B) ⊗ₜ[A] m) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h _ x, h _ y, TensorProduct.smul_tmul]
end
end GLCCurveFlatTensor
