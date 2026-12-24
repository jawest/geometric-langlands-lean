import GLCCurveTensorPointwise
import GLCCurveFlatSymmetry

/-!
Naturality of the pointwise tensor comparison and compatibility of the actual flip on overlaps.
-/

open CategoryTheory TensorProduct GLCCurveConnectionGlue GLCCurveDescent GLCCurveFlat
namespace GLCCurveFlatTensor
noncomputable section
universe u

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 7500

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  {s : Set A} [Finite s] (R : s → Type u)
  [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
  [∀ i : s, IsLocalization (.powers i.val) (R i)]
  [∀ i, Algebra k (R i)] [∀ i, IsScalarTower k A (R i)]
  (hs : Ideal.span s = ⊤)

variable {X Y U V : FlatCharts (k := k) R}
local notation "E" => integrable k R hs
local notation "F" => FlatCharts (k := k) R

theorem compare_arrow (f : X ⟶ U) (g : Y ⟶ V) (i : s)
    (t : R i ⊗[A] (Fixed X.obj ⊗[A] Fixed Y.obj)) :
    invariantTensorCompare R U.obj V.obj i
      ((TensorProduct.map (onTuples (R := R) f) (onTuples (R := R) g)).baseChange (R i) t) =
      TensorProduct.map (Family.lin f i) (Family.lin g i)
        (invariantTensorCompare R X.obj Y.obj i t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t w ht hw => simp only [map_add, ht, hw]
  | tmul b t =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t w ht hw => simp only [tmul_add, map_add, ht, hw]
    | tmul m n =>
      rw [LinearMap.baseChange_tmul, TensorProduct.map_tmul, invariantTensorCompare_tmul,
        invariantTensorCompare_tmul, TensorProduct.map_tmul, map_smul]
      rfl

theorem flatPointwiseIso_naturality (f : X ⟶ U) (g : Y ⟶ V) :
    (E).inverse.map (tensorArrow ((E).functor.map f) ((E).functor.map g)) ≫
        (flatPointwiseIso R hs U V).hom =
      (flatPointwiseIso R hs X Y).hom ≫ flatPointwiseArrow R hs f g := by
  apply family_ext
  funext i
  apply LinearMap.ext
  intro t
  change invariantTensorCompare R U.obj V.obj i
    (chartMap R hs i (tensorArrow ((E).functor.map f) ((E).functor.map g)) t) =
      TensorProduct.map (Family.lin f i) (Family.lin g i)
        (invariantTensorCompare R X.obj Y.obj i t)
  rw [chartMap_eq]
  exact compare_arrow R f g i t

def flatPointwiseBifunctor : F × F ⥤ F where
  obj P := flatPointwise R hs P.1 P.2
  map f := flatPointwiseArrow R hs f.1 f.2
  map_id P := by
    apply family_ext
    funext i
    change TensorProduct.map LinearMap.id LinearMap.id = LinearMap.id
    simp
  map_comp f g := by
    apply family_ext
    funext i
    change TensorProduct.map ((Family.lin g.1 i).comp (Family.lin f.1 i))
      ((Family.lin g.2 i).comp (Family.lin f.2 i)) =
        (TensorProduct.map (Family.lin g.1 i) (Family.lin g.2 i)).comp
          (TensorProduct.map (Family.lin f.1 i) (Family.lin f.2 i))
    rw [TensorProduct.map_comp]

def transportedBifunctor : F × F ⥤ F :=
  ((E).functor.prod (E).functor) ⋙ CategoryTheory.MonoidalCategory.tensor (Objects k A) ⋙ (E).inverse

/-- The explicit overlap tensor and the transported flat tensor agree as bifunctors. -/
def pointwiseBifunctorIso :
    transportedBifunctor (k := k) R hs ≅ flatPointwiseBifunctor (k := k) R hs :=
  NatIso.ofComponents (fun P => flatPointwiseIso R hs P.1 P.2)
    (fun f => flatPointwiseIso_naturality R hs f.1 f.2)

end
end GLCCurveFlatTensor

open CategoryTheory TensorProduct GLCCurveConnectionGlue GLCCurveDescent GLCCurveFlat
namespace GLCCurveDescent
noncomputable section
universe u

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  {s : Set A} [Finite s] (R : s → Type u)
  [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
  [∀ i : s, IsLocalization (.powers i.val) (R i)]
  [∀ i, Algebra k (R i)] [∀ i, IsScalarTower k A (R i)]
  (X Y : Charts k R)

omit [Finite s] in
theorem pairTensor_comm (i j : s) (x : R i ⊗[A] X.M j) (y : R i ⊗[A] Y.M j) :
    (((TensorProduct.comm (R j) (X.M j) (Y.M j)).toLinearMap).restrictScalars A).lTensor (R i)
      (pairTensor R i j (X.M j) (Y.M j) (x ⊗ₜ[A] y)) =
    pairTensor R i j (Y.M j) (X.M j) (y ⊗ₜ[A] x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_tmul, tmul_add, map_add, hx, hy]
  | tmul b m =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, tmul_add, map_add, hx, hy]
    | tmul c n =>
      rw [pairTensor_tmul, LinearMap.lTensor_tmul, pairTensor_tmul, mul_comm b c]
      rfl

omit [Finite s] in
theorem tensorTransition_comm (i j : s) (z : R i ⊗[A] (X.M j ⊗[R j] Y.M j)) :
    tensorTransition R i j Y X
      ((((TensorProduct.comm (R j) (X.M j) (Y.M j)).toLinearMap).restrictScalars A).lTensor (R i) z) =
    (((TensorProduct.comm (R i) (X.M i) (Y.M i)).toLinearMap).restrictScalars A).lTensor (R j)
      (tensorTransition R i j X Y z) := by
  obtain ⟨z,rfl⟩ := (pairTensor R i j (X.M j) (Y.M j)).surjective z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v =>
    rw [pairTensor_comm, tensorTransition_pair, tensorTransition_pair, pairTensor_comm]

def pointwiseSwap (hs : Ideal.span s = ⊤) : pointwise R hs X Y ≅ pointwise R hs Y X :=
  familyIso R (fun i => TensorProduct.comm (R i) (X.M i) (Y.M i))
    (fun i => GLCCurveFlatTensor.swap_horizontal (X.rule i) (Y.rule i))
    (tensorTransition_comm R X Y)

theorem invariantTensorCompare_comm (i : s) (z : R i ⊗[A] (Fixed X ⊗[A] Fixed Y)) :
    invariantTensorCompare R Y X i
      ((TensorProduct.comm A (Fixed X) (Fixed Y)).toLinearMap.baseChange (R i) z) =
    TensorProduct.comm (R i) (X.M i) (Y.M i) (invariantTensorCompare R X Y i z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b t =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | tmul m n =>
      rw [LinearMap.baseChange_tmul, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
        invariantTensorCompare_tmul, invariantTensorCompare_tmul, TensorProduct.comm_tmul,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']

end
end GLCCurveDescent

namespace GLCCurveFlatTensor
noncomputable section
universe u

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  {s : Set A} [Finite s] (R : s → Type u)
  [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
  [∀ i : s, IsLocalization (.powers i.val) (R i)]
  [∀ i, Algebra k (R i)] [∀ i, IsScalarTower k A (R i)]
  (hs : Ideal.span s = ⊤)

local notation "E" => integrable k R hs

def flatPointwiseSwap (X Y : FlatCharts (k := k) R) :
    flatPointwise R hs X Y ≅ flatPointwise R hs Y X :=
  let e := pointwiseSwap R X.obj Y.obj hs
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

theorem flatPointwiseSwap_comparison (X Y : FlatCharts (k := k) R) :
    (E).inverse.map (swapIso ((E).functor.obj X) ((E).functor.obj Y)).hom ≫
        (flatPointwiseIso R hs Y X).hom =
      (flatPointwiseIso R hs X Y).hom ≫ (flatPointwiseSwap R hs X Y).hom := by
  apply family_ext
  funext i
  apply LinearMap.ext
  intro z
  change invariantTensorCompare R Y.obj X.obj i
    (chartMap R hs i (swapIso ((E).functor.obj X) ((E).functor.obj Y)).hom z) =
    TensorProduct.comm (R i) (X.obj.M i) (Y.obj.M i)
      (invariantTensorCompare R X.obj Y.obj i z)
  rw [chartMap_eq]
  exact invariantTensorCompare_comm R X.obj Y.obj i z

end
end GLCCurveFlatTensor
