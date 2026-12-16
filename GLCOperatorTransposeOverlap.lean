import GLCOperatorLocalTranspose
import GLCOperatorTwisted

/-!
# Transpose and the twisted overlap on arbitrary opens

The Laurent adjunction gives compatibility on the entire intersection.
On smaller opens the restrictions of the coordinate basis generate, and
both routes move left scalar multiplication to right multiplication.
-/

open CategoryTheory Opposite AlgebraicGeometry GLCSchemeModulePullback GLCPrincipal
open GLC1.ProjectiveLine GLC1.ProjectiveLine.TwoChart GLC1.ProjectiveLine.Twist
namespace GLCOperatorSheaf
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

variable (k : Type u) [Field k] [CharZero k]
local notation "L" => LaurentPolynomial k

section
variable {R : Type u} [CommRing R] [Algebra k R] [Algebra (Polynomial k) R]
    [IsScalarTower k (Polynomial k) R] (g : Polynomial k) [IsLocalization.Away g R]

omit [CharZero k] in
theorem conjugation_deriv (e : R ≃ₐ[k] LaurentPolynomial k)
    (he : ∀ f : Polynomial k, e (algebraMap (Polynomial k) R f) = f.toLaurent) :
    conjugation k e (deriv k R g).toLinearMap = (GLCLaurent.deriv k).toLinearMap := by
  refine GLCLaurent.moment_ext k ((laurent_order k 1 _).mp
    (conjugation_order k e (order_deriv k R g))) (GLCLaurent.order_deriv k)
    (fun j _ => GLCLaurent.moment_congr k ?_ j)
  intro f
  rw [conjugation_apply, Derivation.coeFn_coe, Derivation.coeFn_coe,
    GLCLaurent.deriv_polynomial, ← he, AlgEquiv.symm_apply_apply, deriv_polynomial, he]

theorem reverseAt_adjoint (e : R ≃ₐ[k] LaurentPolynomial k)
    (he : ∀ f : Polynomial k, e (algebraMap (Polynomial k) R f) = f.toLaurent)
    {n : ℕ} {F : Op k R} (h : F ∈ orderLe k R n) :
    GLCLaurent.Adjoint k (conjugation k e F) (conjugation k e (reverseAt k R g n F)) := by
  rw [order_eq_ordered k R g, ordered] at h
  induction h using Submodule.span_induction with
  | zero =>
    rw [map_zero, map_zero, map_zero]
    intro x y
    simp [GLCLaurent.resPair]
  | add x y _ _ hx hy =>
    rw [map_add, map_add, map_add]
    exact GLCLaurent.adjoint_add k hx hy
  | smul c x _ hx =>
    rw [map_smul, map_smul, map_smul]
    intro a b
    simp only [GLCLaurent.resPair, LinearMap.smul_apply, smul_mul_assoc,
      mul_smul_comm, Finsupp.smul_apply]
    exact congrArg (c • ·) (hx a b)
  | mem x hx =>
    obtain ⟨j,hj,a,rfl⟩ := hx
    rw [reverseAt_term k R g hj, term, map_mul, map_mul, map_pow, map_pow,
      map_neg, conjugation_mult, conjugation_deriv k g e he]
    clear hj
    induction j with
    | zero => rw [pow_zero, pow_zero, mul_one, one_mul]; exact GLCLaurent.adjoint_mult k _
    | succ j ih =>
      rw [pow_succ, pow_succ', ← mul_assoc, mul_assoc (-_)]
      exact GLCLaurent.adjoint_mul k ih (GLCLaurent.adjoint_deriv k)
end

section
variable {W : Scheme.{u}} (p : W ⟶ line k) [IsOpenImmersion p] (U V : W.Opens)

def pullTranspose {n : ℕ} (x : PullSections k p U n) : PullSections k p U n :=
  (chartSection k p U n).symm (localTranspose k _ n (chartSection k p U n x))

theorem pullTranspose_read {n : ℕ} (x : PullSections k p U n) :
    chartSection k p U n (pullTranspose k p U x) =
      localTranspose k _ n (chartSection k p U n x) := Equiv.apply_symm_apply _ _

theorem pullTranspose_twice {n : ℕ} (x : PullSections k p U n) :
    pullTranspose k p U (pullTranspose k p U x) = x := by
  apply (chartSection k p U n).injective
  rw [pullTranspose_read, pullTranspose_read, localTranspose_twice]

theorem pullTranspose_add {n : ℕ} (x y : PullSections k p U n) :
    pullTranspose k p U (x+y) = pullTranspose k p U x + pullTranspose k p U y := by
  apply (chartSection k p U n).injective
  rw [pullTranspose_read, chartSection_add, map_add, chartSection_add,
    pullTranspose_read, pullTranspose_read]

theorem pullTranspose_res (f : V ⟶ U) {n : ℕ} (x : PullSections k p U n) :
    pullTranspose k p V (((pull p).obj (level k n)).val.map f.op x) =
      ((pull p).obj (level k n)).val.map f.op (pullTranspose k p U x) := by
  apply (chartSection k p V n).injective
  rw [pullTranspose_read, chartSection_res, chartSection_res, pullTranspose_read,
    localTranspose_res]

theorem pullTranspose_raise {i j : ℕ} (h : i ≤ j) (x : PullSections k p U i) :
    pullTranspose k p U (((pull p).map (inclusion k h)).val.app (op U) x) =
      ((pull p).map (inclusion k h)).val.app (op U) (pullTranspose k p U x) := by
  apply (chartSection k p U j).injective
  rw [← pullRaise_eq, ← pullRaise_eq, pullTranspose_read, pullRaise, pullRaise,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, pullTranspose_read, localTranspose_raise]

theorem pullTranspose_adjoint (e : Functions k (imageOpen k p ⊤) ≃ₐ[k] L)
    (he : ∀ f, e (algebraMap (Polynomial k) _ f) = f.toLaurent)
    {n : ℕ} (x : PullSections k p ⊤ n) :
    GLCLaurent.Adjoint k (readLaurent k p e n x).val
      (readLaurent k p e n (pullTranspose k p ⊤ x)).val := by
  change GLCLaurent.Adjoint k _
    (conjugation k e (operator k _ n (chartSection k p ⊤ n (pullTranspose k p ⊤ x))).val)
  rw [pullTranspose_read, localTranspose_operator]
  exact reverseAt_adjoint k _ e he (operator k _ n (chartSection k p ⊤ n x)).property

end

local notation "W₀" => Scheme.Opens.toScheme (Overlap.punctured k)
local notation "p₀" => projection k Side.zero
local notation "p₁" => projection k Side.infinity

theorem transpose_twisted_top (z : ℤ) {n : ℕ} (x : PullSections k p₁ ⊤ n) :
    pullTranspose k p₀ ⊤ ((twistedIso k z n).hom.val.app (op ⊤) x) =
      (twistedIso k (-z-2) n).hom.val.app (op ⊤) (pullTranspose k p₁ ⊤ x) := by
  apply (readLaurent k p₀ (zeroLaurent k) n).injective
  apply Subtype.ext
  apply GLCLaurent.adjoint_unique k
    (pullTranspose_adjoint k p₀ (zeroLaurent k) (zeroLaurent_polynomial k)
      ((twistedIso k z n).hom.val.app (op ⊤) x))
  rw [twistedIso_laurent, twistedIso_laurent]
  exact GLCLaurent.adjoint_twistConj k z
    (pullTranspose_adjoint k p₁ (infinityLaurent k) (infinityLaurent_polynomial k) x)

section
variable {W : Scheme.{u}} (p : W ⟶ line k) [IsOpenImmersion p] (U : W.Opens)

def chartOp {n : ℕ} (x : PullSections k p U n) : Op k (Functions k (imageOpen k p U)) :=
  (operator k _ n (chartSection k p U n x)).val

theorem chartOp_injective (n : ℕ) : Function.Injective (chartOp k p U (n := n)) :=
  (Subtype.val_injective.comp (operator k _ n).injective).comp (chartSection k p U n).injective

theorem chartOp_transpose_smul {n : ℕ} (x : PullSections k p U n) (a : Γ(W,U)) :
    chartOp k p U (pullTranspose k p U (a • x)) =
      chartOp k p U (pullTranspose k p U x) * mult k _ ((chartRing k p U).symm a) := by
  rw [chartOp, chartOp, pullTranspose_read, pullTranspose_read, localTranspose_operator,
    localTranspose_operator, chartSection_smul, operator_smul,
    reverseAt_mult k _ _ _ (operator k _ n (chartSection k p U n x)).property]

omit [CharZero k] in
/-- The restrictions of full-intersection sections generate on every open.
This uses the coordinate basis, without surjectivity of restriction. -/
theorem pullSections_induction {n : ℕ} (P : PullSections k p U n → Prop)
    (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (c : Γ(W,U)) x, P x → P (c • x))
    (hr : ∀ x : PullSections k p ⊤ n, P (((pull p).obj (level k n)).val.map
      (homOfLE (show U ≤ ⊤ from le_top)).op x)) (x : PullSections k p U n) : P x := by
  let u := homOfLE (show U ≤ ⊤ from le_top)
  let E := chartSection k p U n
  let J := ULift.{u} (Fin (n+1))
  let basis (i : J) : Sections k (imageOpen k p ⊤) n := fun j => if i = j then 1 else 0
  let y (i : J) : PullSections k p U n := ((pull p).obj (level k n)).val.map u.op
    ((chartSection k p ⊤ n).symm (basis i))
  let a (i : J) := chartRing k p U (E x i)
  have hx : ∀ s : Finset J, ∃ t, P t ∧ ∀ j : J, E t j = if j ∈ s then E x j else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨(0 : Γ(W,U)) • y ⟨0⟩, hs _ _ (hr _), ?_⟩
      intro j
      dsimp only [E]
      rw [chartSection_smul, map_zero, zero_smul, if_neg (by simp)]
      rfl
    | @insert i s his ih =>
      obtain ⟨t,ht,et⟩ := ih
      refine ⟨a i • y i + t, ha _ _ (hs _ _ (hr _)) ht, ?_⟩
      intro j
      have ey : E (y i) j = if i = j then 1 else 0 := by
        dsimp only [E,y]
        rw [chartSection_res, Equiv.apply_symm_apply]
        change res k _ _ (p.opensFunctor.map u) (if i = j then 1 else 0) = _
        split <;> simp
      have ee : E (a i • y i + t) j = E x i * E (y i) j + E t j := by
        dsimp only [E,a]
        rw [chartSection_add, chartSection_smul, RingEquiv.symm_apply_apply]
        rfl
      rw [ee,ey,et]
      by_cases eij : i = j
      · subst j; simp [his]
      · simp [eij, Ne.symm eij]
  obtain ⟨t,ht,et⟩ := hx Finset.univ
  have htx : t = x := E.injective (funext fun j => (et j).trans (if_pos (Finset.mem_univ j)))
  exact htx ▸ ht

end

theorem chartOp_twisted (z : ℤ) (U : (W₀).Opens) {n : ℕ} (x : PullSections k p₁ U n) :
    chartOp k p₀ U ((twistedIso k z n).hom.val.app (op U) x) =
      mult k _ (chartScalar k p₀ U (power k z)) *
        conjugation k (exchange k _ _ (sameBase_projections k) U) (chartOp k p₁ U x) *
        mult k _ (chartScalar k p₀ U (power k (-z))) := by
  rw [chartOp, twistedIso_app, gaugeOn_read, cross_read, gauge_operator, operator_transport]
  rfl

private theorem transpose_twisted_smul (z : ℤ) (U : (W₀).Opens) {n : ℕ}
    (a : Γ(W₀,U)) (x : PullSections k p₁ U n)
    (h : pullTranspose k p₀ U ((twistedIso k z n).hom.val.app (op U) x) =
      (twistedIso k (-z-2) n).hom.val.app (op U) (pullTranspose k p₁ U x)) :
    pullTranspose k p₀ U ((twistedIso k z n).hom.val.app (op U) (a • x)) =
      (twistedIso k (-z-2) n).hom.val.app (op U) (pullTranspose k p₁ U (a • x)) := by
  apply chartOp_injective k p₀ U n
  rw [map_smul, chartOp_transpose_smul, h, chartOp_twisted, chartOp_twisted,
    chartOp_transpose_smul, map_mul, conjugation_mult]
  have he : exchange k _ _ (sameBase_projections k) U ((chartRing k p₁ U).symm a) =
      (chartRing k p₀ U).symm a :=
    congrArg (chartRing k p₀ U).symm (RingEquiv.apply_symm_apply _ a)
  rw [he, mul_assoc, ← map_mul, mul_comm (chartScalar _ _ _ _), map_mul, mul_assoc, mul_assoc, mul_assoc]

/-- The transpose square on the actual pullback modules, on every
overlap open and at every order. -/
theorem transpose_twisted (z : ℤ) (U : (W₀).Opens) {n : ℕ} (x : PullSections k p₁ U n) :
    pullTranspose k p₀ U ((twistedIso k z n).hom.val.app (op U) x) =
      (twistedIso k (-z-2) n).hom.val.app (op U) (pullTranspose k p₁ U x) := by
  refine pullSections_induction k p₁ U (n := n) (fun t =>
    pullTranspose k p₀ U ((twistedIso k z n).hom.val.app (op U) t) =
      (twistedIso k (-z-2) n).hom.val.app (op U) (pullTranspose k p₁ U t))
    ?_ (transpose_twisted_smul k z U) ?_ x
  · intro t s ht hs
    rw [map_add, pullTranspose_add, pullTranspose_add, map_add, ht, hs]
  · intro y
    rw [← twistedIso_res, pullTranspose_res, pullTranspose_res, ← twistedIso_res,
      transpose_twisted_top]

end
end GLCOperatorSheaf
