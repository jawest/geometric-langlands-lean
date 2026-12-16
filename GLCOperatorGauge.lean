import GLCOperatorPullback
import GLCOperatorLaurent

/-!
# Conjugation by an invertible function on an open chart

Conjugating a bounded operator by a change of line frame preserves
left multiplication, restriction, the filtration and composition.
-/

open CategoryTheory Opposite AlgebraicGeometry GLCSchemeModulePullback GLCPrincipal
namespace GLCOperatorSheaf
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

variable (k : Type u) [Field k] [CharZero k]
section
variable {U V : Domain k} (a b : Functions k U)

def gauge {n : ℕ} (s : Sections k U n) : Sections k U n :=
  (operator k U n).symm ⟨mult k _ a * (operator k U n s).val * mult k _ b, by
    have h := order_mul k _ (order_mul k _ (mult_order_zero k _ a)
      (operator k U n s).property) (mult_order_zero k _ b)
    rwa [zero_add, add_zero] at h⟩

theorem gauge_operator {n : ℕ} (s : Sections k U n) :
    (operator k U n (gauge k a b s)).val = mult k _ a * (operator k U n s).val * mult k _ b := by
  rw [gauge, LinearEquiv.apply_symm_apply]

theorem gauge_apply {n : ℕ} (s : Sections k U n) (x : Functions k U) :
    (operator k U n (gauge k a b s)).val x = a * (operator k U n s).val (b * x) := by
  rw [gauge_operator]
  rfl

theorem gauge_inverse (h : a * b = 1) {n : ℕ} (s : Sections k U n) :
    gauge k b a (gauge k a b s) = s := by
  apply section_ext
  intro x
  rw [gauge_apply, gauge_apply, ← mul_assoc b, ← mul_assoc b, mul_comm b a, h, one_mul, one_mul]

theorem gauge_add {n : ℕ} (s t : Sections k U n) :
    gauge k a b (s+t) = gauge k a b s + gauge k a b t := by
  apply (operator k U n).injective
  apply Subtype.ext
  rw [gauge_operator, map_add, map_add]
  change mult k _ a * ((operator k U n s).val + (operator k U n t).val) * mult k _ b =
    (operator k U n (gauge k a b s)).val + (operator k U n (gauge k a b t)).val
  rw [mul_add, add_mul, gauge_operator, gauge_operator]

theorem gauge_smul {n : ℕ} (c : Functions k U) (s : Sections k U n) :
    gauge k a b (c • s) = c • gauge k a b s := by
  apply section_ext
  intro x
  rw [gauge_apply, operator_smul, operator_smul, Module.End.mul_apply, Module.End.mul_apply,
    mult_apply, mult_apply, gauge_apply, mul_left_comm]

theorem gauge_raise {i j : ℕ} (h : i ≤ j) (s : Sections k U i) :
    gauge k a b (raise k U h s) = raise k U h (gauge k a b s) := by
  apply (operator k U j).injective
  apply Subtype.ext
  rw [gauge_operator, operator_raise, operator_raise, gauge_operator]

theorem gauge_compose (h : a * b = 1) {i j : ℕ} (s : Sections k U i) (t : Sections k U j) :
    gauge k a b (compose k U s t) = compose k U (gauge k a b s) (gauge k a b t) := by
  apply section_ext
  intro x
  rw [gauge_apply, compose_apply, compose_apply, gauge_apply, gauge_apply,
    ← mul_assoc b, mul_comm b a, h, one_mul]

theorem gauge_res (f : V ⟶ U) {n : ℕ} (s : Sections k U n) :
    sectionRes k U V f (gauge k a b s) =
      gauge k (res k U V f a) (res k U V f b) (sectionRes k U V f s) := by
  let t := sectionRes k U V f (gauge k a b s)
  let u := gauge k (res k U V f a) (res k U V f b) (sectionRes k U V f s)
  apply (operator k V n).injective
  apply Subtype.ext
  suffices ∀ p, (operator k V n t).val (algebraMap (Polynomial k) (Functions k V) p) =
      (operator k V n u).val (algebraMap (Polynomial k) (Functions k V) p) from
    congrArg (fun F : finiteOrder k (Functions k V) => F.val) (finite_ext k _ (equation k V)
      (forgetBound k _ (operator k V n t)) (forgetBound k _ (operator k V n u)) this)
  intro p
  dsimp only [t,u]
  rw [← (res k U V f).commutes p, operator_res_apply, gauge_apply, gauge_apply, ← map_mul,
    operator_res_apply, map_mul]

end

variable {W : Scheme.{u}} (p : W ⟶ line k) [IsOpenImmersion p] (U V : W.Opens)

omit [CharZero k] in
theorem chartSection_res (f : V ⟶ U) {n : ℕ} (x : PullSections k p U n) :
    chartSection k p V n (((pull p).obj (level k n)).val.map f.op x) =
      sectionRes k _ _ (p.opensFunctor.map f) (chartSection k p U n x) := by
  change readFrame k p V n ((frameIso p n).hom.val.app (op V) _) = _
  erw [PresheafOfModules.naturality_apply]
  exact readFrame_res k p U V f _

omit [CharZero k] in
theorem chartSection_smul {n : ℕ} (c : Γ(W,U)) (x : PullSections k p U n) :
    chartSection k p U n (c • x) = (chartRing k p U).symm c • chartSection k p U n x := by
  change readFrame k p U n ((frameIso p n).hom.val.app (op U) (c • x)) = _
  rw [map_smul]
  exact readFrame_smul k p U _ _

omit [CharZero k] in
theorem chartSection_add {n : ℕ} (x y : PullSections k p U n) :
    chartSection k p U n (x + y) = chartSection k p U n x + chartSection k p U n y := by
  change readFrame k p U n ((frameIso p n).hom.val.app (op U) (x+y)) = _
  rw [map_add, map_add]
  rfl

def chartScalar (a : Γ(W,⊤)) : Functions k (imageOpen k p U) :=
  (chartRing k p U).symm (W.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op a)

omit [CharZero k] in
theorem chartScalar_res (a : Γ(W,⊤)) (f : V ⟶ U) :
    res k _ _ (p.opensFunctor.map f) (chartScalar k p U a) = chartScalar k p V a := by
  rw [chartScalar, ← chartRing_res, chartScalar]
  congr 1
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (W.presheaf.map_comp (homOfLE (show U ≤ ⊤ from le_top)).op f.op).symm) a

omit [CharZero k] in
theorem chartScalar_inv (a b : Γ(W,⊤)) (h : a*b = 1) :
    chartScalar k p U a * chartScalar k p U b = 1 := by
  rw [chartScalar, chartScalar, ← map_mul, ← map_mul, h, map_one, map_one]

variable (a b : Γ(W,⊤))

def gaugeOn {n : ℕ} (x : PullSections k p U n) : PullSections k p U n :=
  (chartSection k p U n).symm
    (gauge k (chartScalar k p U a) (chartScalar k p U b) (chartSection k p U n x))

theorem gaugeOn_read {n : ℕ} (x : PullSections k p U n) :
    chartSection k p U n (gaugeOn k p U a b x) =
      gauge k (chartScalar k p U a) (chartScalar k p U b) (chartSection k p U n x) :=
  Equiv.apply_symm_apply _ _

theorem gaugeOn_inverse (h : a*b = 1) {n : ℕ} (x : PullSections k p U n) :
    gaugeOn k p U b a (gaugeOn k p U a b x) = x := by
  apply (chartSection k p U n).injective
  rw [gaugeOn_read, gaugeOn_read, gauge_inverse k _ _ (chartScalar_inv k p U a b h)]

def gaugeLinear (h : a*b = 1) (n : ℕ) : PullSections k p U n ≃ₗ[Γ(W,U)] PullSections k p U n where
  toFun := gaugeOn k p U a b
  invFun := gaugeOn k p U b a
  left_inv := gaugeOn_inverse k p U a b h
  right_inv := gaugeOn_inverse k p U b a ((mul_comm b a).trans h)
  map_add' x y := by
    apply (chartSection k p U n).injective
    rw [gaugeOn_read, chartSection_add, chartSection_add, gaugeOn_read, gaugeOn_read, gauge_add]
  map_smul' c x := by
    apply (chartSection k p U n).injective
    change chartSection k p U n (gaugeOn k p U a b (c • x)) =
      chartSection k p U n (c • gaugeOn k p U a b x)
    rw [gaugeOn_read, chartSection_smul, chartSection_smul, gaugeOn_read, gauge_smul]

theorem gaugeOn_res (f : V ⟶ U) {n : ℕ} (x : PullSections k p U n) :
    ((pull p).obj (level k n)).val.map f.op (gaugeOn k p U a b x) =
      gaugeOn k p V a b (((pull p).obj (level k n)).val.map f.op x) := by
  apply (chartSection k p V n).injective
  rw [chartSection_res, gaugeOn_read, gaugeOn_read, chartSection_res, gauge_res,
    chartScalar_res, chartScalar_res]

def gaugeIso (h : a*b = 1) (n : ℕ) :
    (pull p).obj (level k n) ≅ (pull p).obj (level k n) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun U => (gaugeLinear k p U.unop a b h n).toModuleIso) (by
      intro U V f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (gaugeOn_res k p U.unop V.unop a b f.unop x).symm))

theorem gaugeOn_compose (h : a*b = 1) {i j : ℕ} (x : PullSections k p U i)
    (y : PullSections k p U j) :
    gaugeOn k p U a b (pullCompose k p U x y) =
      pullCompose k p U (gaugeOn k p U a b x) (gaugeOn k p U a b y) := by
  apply (chartSection k p U (i+j)).injective
  rw [gaugeOn_read, pullCompose, pullCompose, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    gaugeOn_read, gaugeOn_read, gauge_compose k _ _ (chartScalar_inv k p U a b h)]

theorem gaugeOn_raise {i j : ℕ} (hij : i ≤ j) (x : PullSections k p U i) :
    gaugeOn k p U a b (pullRaise k p U hij x) =
      pullRaise k p U hij (gaugeOn k p U a b x) := by
  apply (chartSection k p U j).injective
  rw [gaugeOn_read, pullRaise, pullRaise, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    gaugeOn_read, gauge_raise]

theorem gaugeIso_inclusion (h : a*b = 1) {i j : ℕ} (hij : i ≤ j) :
    (pull p).map (inclusion k hij) ≫ (gaugeIso k p a b h j).hom =
      (gaugeIso k p a b h i).hom ≫ (pull p).map (inclusion k hij) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have he := gaugeOn_raise k p V.unop a b hij x
  rw [pullRaise_eq, pullRaise_eq] at he
  exact he

theorem readLaurent_gauge (e : Functions k (imageOpen k p ⊤) ≃ₐ[k] LaurentPolynomial k)
    {n : ℕ} (x : PullSections k p ⊤ n) :
    (readLaurent k p e n (gaugeOn k p ⊤ a b x)).val =
      GLCLaurent.mult k (e (chartScalar k p ⊤ a)) *
      (readLaurent k p e n x).val * GLCLaurent.mult k (e (chartScalar k p ⊤ b)) := by
  change conjugation k e (operator k _ n
    (chartSection k p ⊤ n (gaugeOn k p ⊤ a b x))).val = _
  rw [gaugeOn_read, gauge_operator, map_mul, map_mul, conjugation_mult, conjugation_mult]
  rfl

end
end GLCOperatorSheaf
