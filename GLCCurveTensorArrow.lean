import GLCCurveFlatTensor

/-!
# Horizontal tensor arrows and comparison squares

At a member of the principal cover we use the linear map of the actual
restriction functor. We check tensor naturality and the three-factor
diagram with the usual associators, without bundling a monoidal category.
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
section Operators
variable {M N P Q : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]
  {C : M →+ (Ω[A⁄k] ⊗[A] M)} {D : N →+ (Ω[A⁄k] ⊗[A] N)}
  {E : P →+ (Ω[A⁄k] ⊗[A] P)} {H : Q →+ (Ω[A⁄k] ⊗[A] Q)}
  (c : Leibniz k A M C) (d : Leibniz k A N D) (e : Leibniz k A P E) (h : Leibniz k A Q H)

theorem tensor_horizontal {f : M →ₗ[A] P} {g : N →ₗ[A] Q}
    (hf : Horizontal C E f) (hg : Horizontal D H g) :
    Horizontal (op c d) (op e h) (TensorProduct.map f g) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x y =>
    rw [TensorProduct.map_tmul, op_tmul, op_tmul, hf, hg, map_add]
    apply congrArg₂ (· + ·)
    · generalize C x = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul ω m => rfl
    · generalize D y = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul ω m => rfl

theorem assoc_horizontal :
    Horizontal (op (rule c d) e) (op c (rule d e))
      (TensorProduct.assoc A M N P).toLinearMap := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul t p =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
    | tmul x y =>
      change op c (rule d e) (x ⊗ₜ[A] (y ⊗ₜ[A] p)) = _
      simp only [op_tmul, map_add, add_assoc]
      refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
      · generalize C x = t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | tmul ω m => rfl
      · generalize D y = t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | tmul ω m => rfl
      · generalize E p = t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | tmul ω m => rfl
end Operators

variable {X Y X' Y' : Objects k A}

def tensorArrow (f : X ⟶ X') (g : Y ⟶ Y') : tensor X Y ⟶ tensor X' Y' :=
  let a : GLCCurveDescent.Arrow X.obj X'.obj := f
  let b : GLCCurveDescent.Arrow Y.obj Y'.obj := g
  show GLCCurveDescent.Arrow (product X.obj Y.obj) (product X'.obj Y'.obj) from
    ⟨TensorProduct.map a.lin b.lin,
      tensor_horizontal X.obj.rule Y.obj.rule X'.obj.rule Y'.obj.rule a.hor b.hor⟩

def reassociate (X Y Z : Objects k A) :
    tensor (tensor X Y) Z ⟶ tensor X (tensor Y Z) :=
  show GLCCurveDescent.Arrow (tensor (tensor X Y) Z).obj (tensor X (tensor Y Z)).obj from
    ⟨(TensorProduct.assoc A X.obj.M Y.obj.M Z.obj.M).toLinearMap,
      assoc_horizontal X.obj.rule Y.obj.rule Z.obj.rule⟩

variable {s : Set A} [Finite s] (R : s → Type u) [∀ i, CommRing (R i)]
  [∀ i, Algebra A (R i)] [∀ i : s, IsLocalization (.powers i.val) (R i)]
  [∀ i, Algebra k (R i)] [∀ i, IsScalarTower k A (R i)]
  (hs : Ideal.span s = ⊤) (i : s)

def chartMap (f : X ⟶ X') :
    (R i ⊗[A] X.obj.M) →ₗ[R i] (R i ⊗[A] X'.obj.M) :=
  Family.lin (X := restrictObj R X.obj) (Y := restrictObj R X'.obj)
    ((integrable k R hs).inverse.map f) i

theorem chartMap_eq (f : X ⟶ X') :
    chartMap R hs i f = (GLCCurveDescent.Arrow.lin (X := X.obj) (Y := X'.obj) f).baseChange (R i) :=
  inverse_map R hs (X := X.obj) (Y := X'.obj) f i

theorem naturality (f : X ⟶ X') (g : Y ⟶ Y') :
    (compare (R i) X'.obj Y'.obj).toLinearMap.comp (chartMap R hs i (tensorArrow f g)) =
    (TensorProduct.map (chartMap R hs i f) (chartMap R hs i g)).comp
      (compare (R i) X.obj Y.obj).toLinearMap := by
  rw [chartMap_eq, chartMap_eq, chartMap_eq]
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
    | tmul x y => rfl

theorem associativity (X Y Z : Objects k A) :
    let α := TensorProduct.assoc (R i) (R i ⊗[A] X.obj.M) (R i ⊗[A] Y.obj.M) (R i ⊗[A] Z.obj.M)
    let l := (compare (R i) X.obj Y.obj).toLinearMap.rTensor (R i ⊗[A] Z.obj.M)
    let r := (compare (R i) Y.obj Z.obj).toLinearMap.lTensor (R i ⊗[A] X.obj.M)
    α.toLinearMap.comp (l.comp (compare (R i) (tensor X Y).obj Z.obj).toLinearMap) =
      r.comp ((compare (R i) X.obj (tensor Y Z).obj).toLinearMap.comp
        (chartMap R hs i (reassociate X Y Z))) := by
  intro α l r
  rw [chartMap_eq]
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, map_add]
  | tmul b t =>
    change (X.obj.M ⊗[A] Y.obj.M) ⊗[A] Z.obj.M at t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a v ha hv => rw [tmul_add, map_add, ha, hv, map_add]
    | tmul u z =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add a v ha hv => simp only [add_tmul, tmul_add, map_add, ha, hv]
      | tmul x y => rfl

end
end GLCCurveFlatTensor
