import GLCOperatorConjugation
import GLCProjectiveLineCharts

/-!
# The overlap transition for the filtered operator sheaves

Use the actual projective-line intersection. In each chart's image of
an overlap open we have bounded operators on the affine function ring.
The two identifications with the overlap ring absorb the scalar change.
-/

open CategoryTheory Opposite AlgebraicGeometry GLCSchemeModulePullback GLCSchemeModuleComposition
open GLC1.ProjectiveLine GLC1.ProjectiveLine.TwoChart GLC1.ProjectiveLine.Twist
namespace GLCOperatorSheaf
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

def frame (X : Scheme.{u}) (n : ℕ) : X.Modules :=
  GLC1.Torus.coordinateSheaf X.sheaf (ULift.{u} (Fin (n+1)))

section
variable {X Y : Scheme.{u}} (p : X ⟶ Y) (n : ℕ)

def toFrame : frame Y n ⟶ (push p).obj (frame X n) where
  val :=
    { app := fun U => ModuleCat.ofHom
        (X := (frame Y n).val.obj U) (Y := ((push p).obj (frame X n)).val.obj U)
        { toFun := fun x j => p.app U.unop (x j)
          map_add' := by intro x y; funext j; exact map_add _ _ _
          map_smul' := by intro r x; funext j; exact map_mul _ _ _ }
      naturality := by
        intro U V f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        funext j
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (p.naturality f)) (x j) }

variable [IsOpenImmersion p]

theorem toFrame_bijective (U : Y.Opens) (hu : U ≤ p.opensRange) :
    Function.Bijective ((toFrame p n).val.app (op U)) := by
  letI := p.isIso_app U hu
  have hb := ConcreteCategory.bijective_of_isIso (p.app U)
  constructor
  · intro x y h
    exact funext fun j => hb.1 (congrFun h j)
  · intro y
    choose x hx using fun j => hb.2 (y j)
    exact ⟨x,funext hx⟩

def frameIso : (pull p).obj (frame Y n) ≅ frame X n :=
  haveI := GLCOpenModuleCriterion.isIso_adjoint p (toFrame p n) (toFrame_bijective p n)
  asIso (((schemeAdj p).homEquiv _ _).symm (toFrame p n))

theorem frameIso_adjoint : (schemeAdj p).homEquiv _ _ (frameIso p n).hom = toFrame p n :=
  Equiv.apply_symm_apply _ _

end

variable (k : Type u) [Field k]
variable {W₀ : Scheme.{u}}
variable (p₁ : W₀ ⟶ line k) [IsOpenImmersion p₁] (p₀ : W₀ ⟶ line k) [IsOpenImmersion p₀]

def SameBase : Prop := ∀ a : k,
  p₁.appTop ((Scheme.ΓSpecIso (.of (Polynomial k))).inv (Polynomial.C a)) =
    p₀.appTop ((Scheme.ΓSpecIso (.of (Polynomial k))).inv (Polynomial.C a))

variable (h : SameBase k p₁ p₀) (U V : W₀.Opens)

abbrev imageOpen : Domain k := p₁ ''ᵁ U

def chartRing : Functions k (imageOpen k p₁ U) ≃+* Γ(W₀, U) :=
  (p₁.appIso U).commRingCatIsoToRingEquiv

theorem chartRing_res (f : V ⟶ U) (x : Γ(W₀, U)) :
    (chartRing k p₁ V).symm (W₀.presheaf.map f.op x) =
      res k _ _ (p₁.opensFunctor.map f) ((chartRing k p₁ U).symm x) :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (p₁.appIso_inv_naturality f.op)) x

theorem chartRing_polynomial (p : Polynomial k) :
    chartRing k p₁ U (algebraMap (Polynomial k) (Functions k (imageOpen k p₁ U)) p) =
      W₀.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
        (p₁.appTop ((Scheme.ΓSpecIso (.of (Polynomial k))).inv p)) := by
  apply (chartRing k p₁ U).symm.injective
  rw [RingEquiv.symm_apply_apply, chartRing_res]
  have he : (chartRing k p₁ ⊤).symm
      (p₁.appTop ((Scheme.ΓSpecIso (.of (Polynomial k))).inv p)) =
      algebraMap (Polynomial k) (Functions k (imageOpen k p₁ ⊤)) p := by
    have h := p₁.app_appIso_inv ⊤
    have h' := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h)
      ((Scheme.ΓSpecIso (.of (Polynomial k))).inv p)
    exact h'.trans ((res k ⊤ _ (homOfLE le_top)).commutes p)
  rw [he, AlgHom.commutes]

def exchange :
    Functions k (imageOpen k p₁ U) ≃ₐ[k] Functions k (imageOpen k p₀ U) where
  __ := (chartRing k p₁ U).trans (chartRing k p₀ U).symm
  commutes' a := by
    apply (chartRing k p₀ U).injective
    change chartRing k p₀ U ((chartRing k p₀ U).symm
      (chartRing k p₁ U (algebraMap (Polynomial k) _ (Polynomial.C a)))) =
      chartRing k p₀ U (algebraMap (Polynomial k) _ (Polynomial.C a))
    rw [RingEquiv.apply_symm_apply, chartRing_polynomial, chartRing_polynomial]
    exact congrArg _ (h a)

theorem exchange_res (f : V ⟶ U) (x : Functions k (imageOpen k p₁ U)) :
    res k _ _ (p₀.opensFunctor.map f) (exchange k p₁ p₀ h U x) =
      exchange k p₁ p₀ h V (res k _ _ (p₁.opensFunctor.map f) x) := by
  obtain ⟨x,rfl⟩ := (chartRing k p₁ U).symm.surjective x
  change res k _ _ _ ((chartRing k p₀ U).symm
    (chartRing k p₁ U ((chartRing k p₁ U).symm x))) =
      (chartRing k p₀ V).symm (chartRing k p₁ V
        (res k _ _ _ ((chartRing k p₁ U).symm x)))
  rw [RingEquiv.apply_symm_apply, ← chartRing_res, ← chartRing_res, RingEquiv.apply_symm_apply]

abbrev LocalFrame (n : ℕ) := (frame W₀ n).val.obj (op U)

def readFrame (n : ℕ) : LocalFrame U n ≃+ Sections k (imageOpen k p₁ U) n where
  toFun x j := (chartRing k p₁ U).symm (x j)
  invFun y j := chartRing k p₁ U (y j)
  left_inv x := funext fun j => RingEquiv.apply_symm_apply _ (x j)
  right_inv y := funext fun j => RingEquiv.symm_apply_apply _ (y j)
  map_add' x y := funext fun j => map_add (chartRing k p₁ U).symm (x j) (y j)

theorem readFrame_res {n : ℕ} (f : V ⟶ U) (x : LocalFrame U n) :
    readFrame k p₁ V n ((frame W₀ n).val.map f.op x) =
      sectionRes k _ _ (p₁.opensFunctor.map f) (readFrame k p₁ U n x) :=
  funext fun j => chartRing_res k p₁ U V f (x j)

theorem readFrame_smul {n : ℕ} (a : Γ(W₀,U)) (x : LocalFrame U n) :
    readFrame k p₁ U n (a • x) = (chartRing k p₁ U).symm a • readFrame k p₁ U n x :=
  funext fun j => map_mul (chartRing k p₁ U).symm a (x j)

variable [CharZero k]

def changeFrame (n : ℕ) : LocalFrame U n ≃ₗ[Γ(W₀,U)] LocalFrame U n where
  __ := (readFrame k p₁ U n).trans
    ((transport k (exchange k p₁ p₀ h U) n).toAddEquiv.trans (readFrame k p₀ U n).symm)
  map_smul' a x := by
    apply (readFrame k p₀ U n).injective
    change readFrame k p₀ U n ((readFrame k p₀ U n).symm
      (transport k (exchange k p₁ p₀ h U) n (readFrame k p₁ U n (a • x)))) =
      readFrame k p₀ U n (a • (readFrame k p₀ U n).symm
        (transport k (exchange k p₁ p₀ h U) n (readFrame k p₁ U n x)))
    have he : exchange k p₁ p₀ h U ((chartRing k p₁ U).symm a) =
        (chartRing k p₀ U).symm a :=
      congrArg (chartRing k p₀ U).symm (RingEquiv.apply_symm_apply _ a)
    rw [AddEquiv.apply_symm_apply, readFrame_smul, readFrame_smul,
      AddEquiv.apply_symm_apply, transport_smul, he]

theorem changeFrame_read {n : ℕ} (x : LocalFrame U n) :
    readFrame k p₀ U n (changeFrame k p₁ p₀ h U n x) =
      transport k (exchange k p₁ p₀ h U) n (readFrame k p₁ U n x) :=
  AddEquiv.apply_symm_apply _ _

theorem changeFrame_res {n : ℕ} (f : V ⟶ U) (x : LocalFrame U n) :
    (frame W₀ n).val.map f.op (changeFrame k p₁ p₀ h U n x) =
      changeFrame k p₁ p₀ h V n ((frame W₀ n).val.map f.op x) := by
  apply (readFrame k p₀ V n).injective
  rw [readFrame_res, changeFrame_read, changeFrame_read, readFrame_res]
  exact transport_res k _ _ _ _ (exchange_res k p₁ p₀ h U V f) _

def sheafChange (n : ℕ) : frame W₀ n ≅ frame W₀ n :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun U => (changeFrame k p₁ p₀ h U.unop n).toModuleIso) (by
      intro U V f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (changeFrame_res k p₁ p₀ h U.unop V.unop f.unop x).symm))

def overlap (n : ℕ) : (pull p₁).obj (level k n) ≅
    (pull p₀).obj (level k n) :=
  frameIso p₁ n ≪≫ sheafChange k p₁ p₀ h n ≪≫
    (frameIso p₀ n).symm

abbrev PullSections (n : ℕ) := ((pull p₁).obj (level k n)).val.obj (op U)

/-- Read sections of the actual pullback in the corresponding affine chart. -/
def chartSection (n : ℕ) : PullSections k p₁ U n ≃ Sections k (imageOpen k p₁ U) n :=
  (Equiv.ofBijective ((frameIso p₁ n).hom.val.app (op U))
    (ConcreteCategory.bijective_of_isIso
      ((SheafOfModules.evaluation.{u} W₀.ringCatSheaf (op U)).mapIso
        (frameIso p₁ n)).hom)).trans (readFrame k p₁ U n).toEquiv

def cross {n : ℕ} (x : PullSections k p₁ U n) : PullSections k p₀ U n :=
  (overlap k p₁ p₀ h n).hom.val.app (op U) x

theorem cross_read {n : ℕ} (x : PullSections k p₁ U n) :
    chartSection k p₀ U n (cross k p₁ p₀ h U x) =
      transport k (exchange k p₁ p₀ h U) n (chartSection k p₁ U n x) := by
  have he : (overlap k p₁ p₀ h n).hom ≫ (frameIso p₀ n).hom =
      (frameIso p₁ n).hom ≫ (sheafChange k p₁ p₀ h n).hom := by simp [overlap]
  have hx := congrArg (fun f : (pull p₁).obj (level k n) ⟶ frame W₀ n =>
    f.val.app (op U) x) he
  exact (congrArg (readFrame k p₀ U n) hx).trans
    (changeFrame_read k p₁ p₀ h U ((frameIso p₁ n).hom.val.app (op U) x))

theorem cross_res {n : ℕ} (f : V ⟶ U) (x : PullSections k p₁ U n) :
    ((pull p₀).obj (level k n)).val.map f.op (cross k p₁ p₀ h U x) =
      cross k p₁ p₀ h V (((pull p₁).obj (level k n)).val.map f.op x) :=
  (PresheafOfModules.naturality_apply (overlap k p₁ p₀ h n).hom.val f.op x).symm

def pullRaise {a b : ℕ} (hab : a ≤ b) (x : PullSections k p₁ U a) :
    PullSections k p₁ U b :=
  (chartSection k p₁ U b).symm (raise k _ hab (chartSection k p₁ U a x))

theorem cross_raise {a b : ℕ} (hab : a ≤ b) (x : PullSections k p₁ U a) :
    cross k p₁ p₀ h U (pullRaise k p₁ U hab x) =
      pullRaise k p₀ U hab (cross k p₁ p₀ h U x) := by
  apply (chartSection k p₀ U b).injective
  rw [cross_read, pullRaise, pullRaise, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    cross_read, transport_raise]

def pullCompose {a b : ℕ} (x : PullSections k p₁ U a) (y : PullSections k p₁ U b) :
    PullSections k p₁ U (a+b) :=
  (chartSection k p₁ U (a+b)).symm
    (compose k _ (chartSection k p₁ U a x) (chartSection k p₁ U b y))

theorem cross_compose {a b : ℕ} (x : PullSections k p₁ U a) (y : PullSections k p₁ U b) :
    cross k p₁ p₀ h U (pullCompose k p₁ U x y) =
      pullCompose k p₀ U (cross k p₁ p₀ h U x) (cross k p₁ p₀ h U y) := by
  apply (chartSection k p₀ U (a+b)).injective
  rw [cross_read, pullCompose, pullCompose, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    cross_read, cross_read, transport_compose]

omit [CharZero k] in
theorem sameBase_projections :
    SameBase k (projection k Side.infinity) (projection k Side.zero) := by
  intro a
  apply (Twist.coeff k).injective
  change TwoChart.coordinates k (_ ≫ Limits.pullback.snd _ _) (Polynomial.C a) =
    TwoChart.coordinates k (_ ≫ Limits.pullback.fst _ _) (Polynomial.C a)
  rw [second_polynomial, first_polynomial, Polynomial.toLaurent_C, LaurentPolynomial.invert_C]

/-- Inversion transition from the infinity chart to the zero chart. -/
def inversionIso (n : ℕ) : (pull (projection k Side.infinity)).obj (level k n) ≅
    (pull (projection k Side.zero)).obj (level k n) :=
  overlap k _ _ (sameBase_projections k) n

end
end GLCOperatorSheaf
