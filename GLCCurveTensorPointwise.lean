import GLCCurveTensorDescentDatum
import GLCCurveTensorMonoidal

/-!
# The pointwise tensor of flat connections on a principal cover

Construct the tensor of two chart families, with its actual transitions
and horizontal maps, and identify its underlying object with restriction
of the tensor of the realized global flat connections. This file does not
yet package monoidal coherence or a monoidal descent equivalence.
-/

open TensorProduct GLCCurvePairwise GLCCurveConnectionGlue
namespace GLCCurveDescent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] [Algebra.FormallyEtale A B]
  {P Q : Type u} [AddCommGroup P] [Module A P] [Module B P] [IsScalarTower A B P]
  [AddCommGroup Q] [Module A Q] [Module B Q] [IsScalarTower A B Q]

theorem baseForms_natural_linear (f : P →ₗ[B] Q) (z : Ω[B⁄k] ⊗[B] P) :
    baseForms k A B Q (f.lTensor (Ω[B⁄k]) z) =
      (f.restrictScalars A).lTensor (Ω[A⁄k]) (baseForms k A B P z) := by
  obtain ⟨w,rfl⟩ := (baseForms k A B P).symm.surjective z
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul ω m =>
    have e : (baseForms k A B P).symm (ω ⊗ₜ[A] m) =
        KaehlerDifferential.map k k A B ω ⊗ₜ[B] m :=
      (LinearEquiv.symm_apply_eq _).mpr (baseForms_map k A B P ω m).symm
    rw [e, LinearMap.lTensor_tmul, baseForms_map, baseForms_map, LinearMap.lTensor_tmul]
    rfl

theorem inBase_horizontal_equiv
    {C : P →+ (Ω[B⁄k] ⊗[B] P)} {D : Q →+ (Ω[B⁄k] ⊗[B] Q)}
    (f : P ≃ₗ[B] Q) (h : Horizontal C D f.toLinearMap) :
    Horizontal (inBase k A B P C) (inBase k A B Q D)
      (f.restrictScalars A).toLinearMap := by
  intro z
  change baseForms k A B Q (D (f z)) =
    (f.toLinearMap.restrictScalars A).lTensor (Ω[A⁄k]) (baseForms k A B P (C z))
  have he : D (f z) = f.toLinearMap.lTensor (Ω[B⁄k]) (C z) := h z
  rw [he, baseForms_natural_linear]

end
end GLCCurveDescent


open TensorProduct GLCCurvePairwise GLCCurveConnectionGlue
namespace GLCCurveDescent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  {s : Set A} (R : s → Type u)
  [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
  [∀ i : s, IsLocalization (.powers i.val) (R i)]
  [∀ i, Algebra k (R i)] [∀ i, IsScalarTower k A (R i)]
  {P Q : s → Type u} [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)]
  [∀ i, Module (R i) (P i)] [∀ i, IsScalarTower A (R i) (P i)]
  [∀ i, AddCommGroup (Q i)] [∀ i, Module A (Q i)]
  [∀ i, Module (R i) (Q i)] [∀ i, IsScalarTower A (R i) (Q i)]
  {C : ∀ i, P i →+ (Ω[R i⁄k] ⊗[R i] P i)}
  {D : ∀ i, Q i →+ (Ω[R i⁄k] ⊗[R i] Q i)}
  (hC : ∀ i, Leibniz k (R i) (P i) (C i)) (hD : ∀ i, Leibniz k (R i) (Q i) (D i))

theorem twice_horizontal_of_chart (i j : s) (e : P j ≃ₗ[R j] Q j)
    (he : Horizontal (C j) (D j) e.toLinearMap) :
    Horizontal (twice R P C hC i j) (twice R Q D hD i j)
      ((e.toLinearMap.restrictScalars A).lTensor (R i)) := by
  letI := etaleChart R i
  letI := etaleChart R j
  have h := product_horizontal (f := LinearEquiv.refl A (R i)) (g := e.restrictScalars A)
    (ringD_rule k A (R i)) (inBase_rule k A (R j) (P j) _ (hC j))
    (ringD_rule k A (R i)) (inBase_rule k A (R j) (Q j) _ (hD j))
    identity_horizontal (inBase_horizontal_equiv e he)
  have eq : (TensorProduct.congr (LinearEquiv.refl A (R i)) (e.restrictScalars A)).toLinearMap =
      (e.toLinearMap.restrictScalars A).lTensor (R i) := by
    apply TensorProduct.ext
    apply LinearMap.ext₂
    intro b m
    rfl
  rw [eq] at h
  exact h

end
end GLCCurveDescent

open TensorProduct GLCCurvePairwise GLCCurveConnectionGlue GLCCurveModuleGlue
namespace GLCCurveDescent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  (X : Global k A) {P : Type u} [AddCommGroup P] [Module B P]
  (e : B ⊗[A] X.M ≃ₗ[B] P)
  {F : P →+ (Ω[B⁄k] ⊗[B] P)} (hF : Leibniz k B P F)

include hF in
theorem horizontal_chart_of_restricts (he : Restricts X.op e F) :
    Horizontal (localOp B X) F e.toLinearMap := by
  have comp : ∀ z : Ω[B⁄k] ⊗[B] (B ⊗[A] X.M),
      readForm k e (e.toLinearMap.lTensor (Ω[B⁄k]) z) =
        AlgebraTensorModule.cancelBaseChange A B B (Ω[B⁄k]) X.M z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul ω v =>
      rw [LinearMap.lTensor_tmul, readForm, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
        LinearEquiv.refl_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have gen (m : X.M) :
      F (e (1 ⊗ₜ[A] m)) =
        e.toLinearMap.lTensor (Ω[B⁄k]) (localOp B X (1 ⊗ₜ[A] m)) := by
    apply (readForm k e).injective
    rw [he m, comp, localOp_one, LinearEquiv.apply_symm_apply]
  intro v
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul b m =>
    change F (e (b ⊗ₜ[A] m)) = e.toLinearMap.lTensor (Ω[B⁄k]) (localOp B X (b ⊗ₜ[A] m))
    have h : b ⊗ₜ[A] m = b • ((1 : B) ⊗ₜ[A] m) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h, map_smul, hF, localRule, map_add, map_smul, LinearMap.lTensor_tmul, gen]
    rfl

variable {s : Set A} [Finite s] (R : s → Type u)
  [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
  [∀ i : s, IsLocalization (.powers i.val) (R i)]
  [∀ i, Algebra k (R i)] [∀ i, IsScalarTower k A (R i)]
  (hs : Ideal.span s = ⊤) (L M : Charts k R)

theorem invariantTensorCompare_horizontal (i : s) :
    Horizontal (localOp (R i) (GLCCurveFlatTensor.product (realize hs L) (realize hs M)))
      (GLCCurveFlatTensor.op (L.rule i) (M.rule i)) (invariantTensorCompare R L M i).toLinearMap := by
  have h := GLCCurveFlatTensor.tensor_horizontal (f := (patch L i).toLinearMap) (g := (patch M i).toLinearMap)
    (localRule (R i) (realize hs L)) (localRule (R i) (realize hs M)) (L.rule i) (M.rule i)
    (horizontal_chart_of_restricts (realize hs L) (patch L i) (L.rule i) (realize_restrict hs L i))
    (horizontal_chart_of_restricts (realize hs M) (patch M i) (M.rule i) (realize_restrict hs M i))
  exact compose_horizontal (GLCCurveFlatTensor.horizontal (R i) (realize hs L) (realize hs M)) h

end
end GLCCurveDescent

open TensorProduct GLCCurvePairwise GLCCurveConnectionGlue
namespace GLCCurveDescent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 7500

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  {s : Set A} [Finite s] (R : s → Type u)
  [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
  [∀ i : s, IsLocalization (.powers i.val) (R i)]
  [∀ i, Algebra k (R i)] [∀ i, IsScalarTower k A (R i)]
  (hs : Ideal.span s = ⊤) (X Y : Charts k R)

local notation "V" => (fun l => X.M l ⊗[R l] Y.M l)
local notation "ops" => (fun l => GLCCurveFlatTensor.op (X.rule l) (Y.rule l))
local notation "rules" => (fun l => GLCCurveFlatTensor.rule (X.rule l) (Y.rule l))

include hs in
theorem tensorTransition_twice_horizontal (i j : s) :
    Horizontal (twice R V ops rules i j) (twice R V ops rules j i)
      (tensorTransition R i j X Y).toLinearMap := by
  let Z := GLCCurveFlatTensor.product (realize hs X) (realize hs Y)
  let locals (l : s) := localOp (R l) Z
  let lrules (l : s) := localRule (R l) Z
  let ei := TensorProduct.congr (LinearEquiv.refl A (R i))
    ((invariantTensorCompare R X Y j).restrictScalars A)
  let ej := TensorProduct.congr (LinearEquiv.refl A (R j))
    ((invariantTensorCompare R X Y i).restrictScalars A)
  let sw := TensorProduct.leftComm A (R i) (R j) Z.M
  have rei : ei.toLinearMap =
      ((invariantTensorCompare R X Y j).toLinearMap.restrictScalars A).lTensor (R i) := by
    apply TensorProduct.ext
    apply LinearMap.ext₂
    intro b m
    rfl
  have rej : ej.toLinearMap =
      ((invariantTensorCompare R X Y i).toLinearMap.restrictScalars A).lTensor (R j) := by
    apply TensorProduct.ext
    apply LinearMap.ext₂
    intro b m
    rfl
  have hi := twice_horizontal_of_chart R
    (P := fun l : s => R l ⊗[A] Z.M) (Q := fun l : s => X.M l ⊗[R l] Y.M l)
    (C := locals) (D := ops) lrules rules i j
    (invariantTensorCompare R X Y j) (invariantTensorCompare_horizontal R hs X Y j)
  rw [← rei] at hi
  have hj := twice_horizontal_of_chart R
    (P := fun l : s => R l ⊗[A] Z.M) (Q := fun l : s => X.M l ⊗[R l] Y.M l)
    (C := locals) (D := ops) lrules rules j i
    (invariantTensorCompare R X Y i) (invariantTensorCompare_horizontal R hs X Y i)
  rw [← rej] at hj
  have hsw := swap_horizontal R Z i j
  have hh := compose_horizontal (inverse_horizontal ei hi) (compose_horizontal hsw hj)
  have eq : (ej.toLinearMap.comp sw.toLinearMap).comp ei.symm.toLinearMap =
      (tensorTransition R i j X Y).toLinearMap := by
    apply LinearMap.ext
    intro z
    obtain ⟨w,rfl⟩ := ei.surjective z
    change ej (sw (ei.symm (ei w))) = tensorTransition R i j X Y (ei w)
    rw [LinearEquiv.symm_apply_apply]
    have hh := invariantTensor_square R X Y i j w
    have ih := LinearMap.congr_fun rei w
    have jh := LinearMap.congr_fun rej (sw w)
    change ei w = _ at ih
    change ej (sw w) = _ at jh
    rw [ih, jh]
    exact hh.symm
  erw [eq] at hh
  exact hh

end
end GLCCurveDescent

open CategoryTheory TensorProduct GLCCurvePairwise GLCCurveConnectionGlue
namespace GLCCurveDescent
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
  (hs : Ideal.span s = ⊤) (X Y : Charts k R)

local notation "G" => GLCCurveFlatTensor.product (realize hs X) (realize hs Y)

/-- The pointwise tensor operator with the explicit ordered overlap transitions. -/
def pointwise : Charts k R where
  M i := X.M i ⊗[R i] Y.M i
  T := tensorTransitions R X Y
  op i := GLCCurveFlatTensor.op (X.rule i) (Y.rule i)
  rule i := GLCCurveFlatTensor.rule (X.rule i) (Y.rule i)
  hor := tensorTransition_twice_horizontal R hs X Y

def pointwiseComparison :
    Family (restrictObj R G) (pointwise R hs X Y) where
  lin i := (invariantTensorCompare R X Y i).toLinearMap
  hor i := invariantTensorCompare_horizontal R hs X Y i
  square i j z := invariantTensor_square R X Y i j z

/-- A chartwise horizontal isomorphism that commutes with the actual
overlap maps is an isomorphism in the ordinary category of charts. -/
def familyIso {S T : Charts k R} (e : ∀ i, S.M i ≃ₗ[R i] T.M i)
    (h : ∀ i, Horizontal (S.op i) (T.op i) (e i).toLinearMap)
    (comm : ∀ i j (z : R i ⊗[A] S.M j),
      T.T.map i j (((e j).toLinearMap.restrictScalars A).lTensor (R i) z) =
        ((e i).toLinearMap.restrictScalars A).lTensor (R j) (S.T.map i j z)) : S ≅ T := by
  let u (i j : s) := TensorProduct.congr (LinearEquiv.refl A (R i)) ((e j).restrictScalars A)
  have ue (i j : s) : (u i j).toLinearMap =
      ((e j).toLinearMap.restrictScalars A).lTensor (R i) := by
    apply TensorProduct.ext
    apply LinearMap.ext₂
    intro b m
    rfl
  have ui (i j : s) : (u i j).symm.toLinearMap =
      ((e j).symm.toLinearMap.restrictScalars A).lTensor (R i) := by
    apply TensorProduct.ext
    apply LinearMap.ext₂
    intro b m
    rfl
  refine ⟨⟨fun i => (e i).toLinearMap, h, comm⟩,
    ⟨fun i => (e i).symm.toLinearMap, fun i => inverse_horizontal (e i) (h i), ?_⟩, ?_, ?_⟩
  · intro i j z
    rw [← ui i j, ← ui j i]
    apply (u j i).injective
    change u j i (S.T.map i j ((u i j).symm z)) =
      u j i ((u j i).symm (T.T.map i j z))
    rw [LinearEquiv.apply_symm_apply]
    obtain ⟨w,rfl⟩ := (u i j).surjective z
    rw [LinearEquiv.symm_apply_apply]
    have hh := comm i j w
    rw [← ue i j, ← ue j i] at hh
    exact hh.symm
  · apply family_ext
    funext i
    apply LinearMap.ext
    intro m
    exact (e i).symm_apply_apply m
  · apply family_ext
    funext i
    apply LinearMap.ext
    intro m
    exact (e i).apply_symm_apply m

/-- Pointwise tensor agrees, as descent data with connection, with restricting
the tensor of the realized global objects. -/
def pointwiseIso : restrictObj R G ≅ pointwise R hs X Y :=
  familyIso R (invariantTensorCompare R X Y)
    (invariantTensorCompare_horizontal R hs X Y) (invariantTensor_square R X Y)

end
end GLCCurveDescent

open CategoryTheory TensorProduct GLCCurveConnectionGlue
namespace GLCCurveDescent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 7500

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  {s : Set A} [Finite s] (R : s → Type u)
  [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
  [∀ i : s, IsLocalization (.powers i.val) (R i)]
  [∀ i, Algebra k (R i)] [∀ i, IsScalarTower k A (R i)]
  (hs : Ideal.span s = ⊤) {X Y U V : Charts k R}

/-- Tensor two actual descent morphisms, using the explicit overlap square. -/
def pointwiseArrow (f : Family X U) (g : Family Y V) :
    Family (pointwise R hs X Y) (pointwise R hs U V) where
  lin i := TensorProduct.map (f.lin i) (g.lin i)
  hor i := GLCCurveFlatTensor.tensor_horizontal (X.rule i) (Y.rule i) (U.rule i) (V.rule i)
    (f.hor i) (g.hor i)
  square i j z := tensorTransition_square R i j f g z

end
end GLCCurveDescent

open CategoryTheory TensorProduct GLCCurveDescent GLCCurveFlat
namespace GLCCurveFlatTensor
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 7500

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  {s : Set A} [Finite s] (R : s → Type u)
  [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
  [∀ i : s, IsLocalization (.powers i.val) (R i)]
  [∀ i, Algebra k (R i)] [∀ i, IsScalarTower k A (R i)]
  (hs : Ideal.span s = ⊤)

abbrev FlatCharts := (chartFlat k R).FullSubcategory

def flatPointwise (X Y : FlatCharts (k := k) R) : FlatCharts (k := k) R where
  obj := pointwise R hs X.obj Y.obj
  property i := flat (X.obj.rule i) (Y.obj.rule i) (X.property i) (Y.property i)

def flatPointwiseArrow {X Y Z W : FlatCharts (k := k) R} (f : X ⟶ Z) (g : Y ⟶ W) :
    flatPointwise R hs X Y ⟶ flatPointwise R hs Z W :=
  pointwiseArrow R hs f g

/-- The tensor transported through the flat descent equivalence is isomorphic
to the explicit pointwise flat tensor, with the actual overlap maps. -/
def flatPointwiseIso (X Y : FlatCharts (k := k) R) :
    let E := integrable k R hs
    E.inverse.obj (tensor (E.functor.obj X) (E.functor.obj Y)) ≅ flatPointwise R hs X Y := by
  let e := pointwiseIso R hs X.obj Y.obj
  exact ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

end
end GLCCurveFlatTensor
