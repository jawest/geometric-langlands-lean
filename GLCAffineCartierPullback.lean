import GLCAffineCartierLaurentTensor

/-!
# Localized polynomial pullback in Laurent coordinates

The comparison carries differentiation of the Laurent tensor factor
to the localized affine connection. Its unit and counit can be evaluated
on arbitrary fractions.
-/

open CategoryTheory Polynomial GLCAffineOperator TensorProduct
namespace GLCAffineCartier.Punctured
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
attribute [local instance] baseAction pullAction

variable {k : Type u} [Field k] (p : ℕ) [CharP k p] [NeZero p]
local notation "Sₓ" => Submonoid.powers (X : k[X])
local notation "B" => AwayX k
local notation "B₀" => LaurentBase k p
local notation "F" => CategoryTheory.Equivalence.functor (equivalence k p)
local notation "H" => CategoryTheory.Equivalence.inverse (equivalence k p)
local notation "G" => CategoryTheory.Equivalence.functor (onOpen k p)
variable (M : ModuleCat.{u} k[X])

def scalarHom : HorizontalHom ((G).obj (localBase k M)).obj
    (onPuncture ((F).obj M)).obj :=
  (upstairs k p).ι.map ((scalarIso k p).hom.app M)

private def compareLinear :
    ((G).obj (localBase k M)).obj.carrier ≃ₗ[k[X]] LocalizedModule Sₓ ((F).obj M).carrier where
  __ := (scalarHom p M).hom
  invFun := ((upstairs k p).ι.map ((scalarIso k p).inv.app M)).hom
  left_inv x := congrArg (fun f : (G).obj (localBase k M) ⟶ (G).obj (localBase k M) =>
    ((upstairs k p).ι.map f).hom x)
    ((scalarIso k p).hom_inv_id_app M)
  right_inv x := congrArg (fun f : onPuncture ((F).obj M) ⟶ onPuncture ((F).obj M) =>
    ((upstairs k p).ι.map f).hom x)
    ((scalarIso k p).inv_hom_id_app M)

/-- Laurent pullback along Y ↦ X^p is the localization at X of affine pullback. -/
def pullbackEquiv :
    B ⊗[B₀] (localBase k M).obj ≃ₗ[B] LocalizedModule Sₓ ((F).obj M).carrier := by
  let N := (G).obj (localBase k M)
  let i : Module.End k[X] N.obj.carrier := LinearMap.id
  letI : IsLocalizedModule Sₓ i := N.property
  letI : IsScalarTower k[X] B N.obj.carrier := IsLocalizedModule.isScalarTower_module Sₓ i
  exact (laurentTensorEquiv p (localBase k M)).trans
    ((compareLinear p M).extendScalarsOfIsLocalization Sₓ B)

theorem pullback_derivative (b : B) (x : (localBase k M).obj) :
    (onPuncture ((F).obj M)).obj.conn.op (pullbackEquiv p M (b ⊗ₜ[B₀] x)) =
      pullbackEquiv p M (derivAwayX k b ⊗ₜ[B₀] x) := by
  exact ((scalarHom p M).comm (laurentTensorEquiv p (localBase k M) (b ⊗ₜ[B₀] x))).symm.trans
    (congrArg (scalarHom p M).hom (laurentTensor_derivative p (localBase k M) b x))

theorem pullback_unit (x : (localBase k M).obj) :
    pullbackEquiv p M ((1 : B) ⊗ₜ[B₀] x) =
      underlying (onPuncture ((F).obj M)).obj (chartKernelEquiv ((F).obj M)
        ((downstairs k).ι.map ((baseOpen k).map ((equivalence k p).unit.app M)) x)) := by
  change (scalarHom p M).hom (laurentTensorEquiv p (localBase k M) _) = _
  rw [laurentTensor_tmul, map_one]
  exact congrArg (fun f : localBase k M ⟶ (onOpen k p).inverse.obj (onPuncture ((F).obj M)) =>
    underlying (onPuncture ((F).obj M)).obj
    ((downstairs k).ι.map f x)) (local_unit k p M)

variable {p}

private theorem map_insert {L N : (downstairs k).FullSubcategory} (f : L ⟶ N) (x : L.obj) :
    ((upstairs k p).ι.map ((G).map f)).hom (unitValue p L x) =
      unitValue p N ((downstairs k).ι.map f x) := by
  exact congrArg (fun g : L ⟶ (onOpen k p).inverse.obj ((G).obj N) =>
    inclusion ((G).obj N) ((downstairs k).ι.map g x))
    ((onOpen k p).unit.naturality f).symm

/-- The punctured functor acts on Laurent tensors by applying f to the right factor. -/
theorem laurentTensor_natural {L N : (downstairs k).FullSubcategory} (f : L ⟶ N)
    (b : B) (x : L.obj) :
    ((upstairs k p).ι.map ((G).map f)).hom (laurentTensorEquiv p L (b ⊗ₜ[B₀] x)) =
      laurentTensorEquiv p N (b ⊗ₜ[B₀] ((downstairs k).ι.map f x)) := by
  let g := (upstairs k p).ι.map ((G).map f)
  have hg : ∀ a : k[X], ∀ y, g.hom (a • y) =
      act ((G).obj N).property (algebraMap k[X] B a) (g.hom y) :=
    fun a y => (map_smul g.hom a y).trans (act_polynomial _ a _).symm
  exact (move_scalar ((G).obj L).property ((G).obj N).property
    (RingHom.id B) g.hom.toAddMonoidHom hg b (unitValue p L x)).trans
      (congrArg (act ((G).obj N).property b) (map_insert (p := p) f x))

theorem pullback_natural {N : ModuleCat.{u} k[X]}
    (f : M ⟶ N) (b : B) (x : (localBase k M).obj) :
    (punctureMap ((F).map f)).hom (pullbackEquiv p M (b ⊗ₜ[B₀] x)) =
      pullbackEquiv p N (b ⊗ₜ[B₀] ((downstairs k).ι.map ((baseOpen k).map f) x)) := by
  let z := laurentTensorEquiv p (localBase k M) (b ⊗ₜ[B₀] x)
  exact (congrArg (fun h : (G).obj (localBase k M) ⟶ onPuncture ((F).obj N) =>
    ((upstairs k p).ι.map h).hom z) ((scalarIso k p).hom.naturality f).symm).trans
      (congrArg (scalarHom p N).hom (laurentTensor_natural (p := p) ((baseOpen k).map f) b x))

private theorem evaluate_laurent (Q : (upstairs k p).FullSubcategory)
    (b : B) (y : ((onOpen k p).inverse.obj Q).obj) :
    evaluate Q (laurentTensorEquiv p ((onOpen k p).inverse.obj Q) (b ⊗ₜ[B₀] y)) =
      act Q.property b (inclusion Q y) := by
  rw [laurentTensor_tmul, evaluate_scalar, evaluate_unit]

private theorem counit_apply_tensor (P : Differential k p)
    (N : (downstairs k).FullSubcategory) (f : N ⟶ (onOpen k p).inverse.obj (onPuncture P))
    (b : B) (x : N.obj) :
    evaluate (onPuncture P) (((upstairs k p).ι.map ((G).map f)).hom
      (laurentTensorEquiv p N (b ⊗ₜ[B₀] x))) =
      act (onPuncture P).property b (inclusion (onPuncture P) ((downstairs k).ι.map f x)) := by
  rw [laurentTensor_natural, evaluate_laurent]


omit [CharP k p] [NeZero p] in
private theorem applySquare {A B' C D : (upstairs k p).FullSubcategory}
    {a : A ⟶ B'} {b : B' ⟶ D} {c : A ⟶ C} {d : C ⟶ D}
    (h : a ≫ b = c ≫ d) (z : A.obj.carrier) :
    ((upstairs k p).ι.map b).hom (((upstairs k p).ι.map a).hom z) =
      ((upstairs k p).ι.map d).hom (((upstairs k p).ι.map c).hom z) :=
  congrArg (fun e : A ⟶ D => ((upstairs k p).ι.map e).hom z) h

private theorem evaluate_comparison (P : Differential k p)
    (z : ((G).obj (localBase k ((H).obj P))).obj.carrier) :
    (punctureMap ((equivalence k p).counit.app P)).hom
      ((scalarHom p ((H).obj P)).hom z) =
    evaluate (onPuncture P)
      (((upstairs k p).ι.map ((G).map ((kernelIso k p).hom.app P))).hom z) := by
  exact applySquare (local_counit k p P) z

theorem pullback_counit (P : Differential k p) (b : B) (x : (localBase k ((H).obj P)).obj) :
    (punctureMap ((equivalence k p).counit.app P)).hom
      (pullbackEquiv p ((H).obj P) (b ⊗ₜ[B₀] x)) =
      act (onPuncture P).property b
        (underlying (onPuncture P).obj (chartKernelEquiv P x)) := by
  let N := localBase k ((H).obj P)
  refine (evaluate_comparison P (laurentTensorEquiv p N (b ⊗ₜ[B₀] x))).trans ?_
  refine (counit_apply_tensor P N ((kernelIso k p).hom.app P) b x).trans ?_
  exact congrArg (fun y => act (onPuncture P).property b (underlying (onPuncture P).obj y))
    (kernelIso_apply k p P x)

end
end GLCAffineCartier.Punctured
