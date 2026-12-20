import GLCProjectiveOrigin
import GLCProjectiveCoefficient
import GLCAffineCechBaseChange
import GLCAffineCartierRecoveredTensor

/-!
## Field extension of ordinary connections on the split two-chart line

The cartesian scheme square is in GLCProjectiveCoefficient. Use its
coefficient projection for the module pullback and its specified origin
square for the comparison on fibers. The relative derivations are the
actual signed ones on the glued schemes.
-/

namespace GLCProjectiveGlobal.Origin.Change
open CategoryTheory AlgebraicGeometry Opposite Polynomial
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
open GLC1.ProjectiveLine TwoChart Equalizer Cohomology
open GLCAffineCartier.Forms (Relative parameter parameter_chart ringChart)
open Cartier.FieldChange (coefficients chart_coefficients preimage over_base)
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 1200
set_option synthInstance.maxHeartbeats 130000
set_option quotPrecheck false
variable {k K : Type u} [Field k] [Field K] (φ : k →+* K)
local notation "Z₀" => model k
local notation "Z₁" => model K
local notation "π₀" => coefficients k φ
local notation "σ₀" => Spec.map (CommRingCat.ofHom φ)
local notation:max "𝒪" X:max => SheafOfModules.unit (Scheme.ringCatSheaf X)
local notation "Ω₀" => sheaf k (-2)
local notation "Ω₁" => sheaf K (-2)
local notation "δ₀" => signedDifferential (k := k)
local notation "δ₁" => signedDifferential (k := K)
local notation "F₀" => SheafOfModules.toSheaf (Z₀).ringCatSheaf
local notation "F₁" => SheafOfModules.toSheaf (Z₁).ringCatSheaf

section
/-- The specified origin, including its residue field map. -/
theorem point_square : RigidLine.point K ≫ π₀ = σ₀ ≫ RigidLine.point k := by
  unfold RigidLine.point
  rw [Category.assoc, chart_coefficients, ← Category.assoc, ← Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg (fun f => Spec.map f ≫ chartMap k Side.zero)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  change eval 0 (p.map φ) = φ (eval 0 p)
  rw [eval_map, ← eval₂_at_apply, map_zero]

theorem change_constant (r : k) :
    (π₀).appTop (Sections.baseScalars k r) = Sections.baseScalars K (φ r) := by
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ (Sections.base k).appTop ≫ (π₀).appTop) r =
    (CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of K)).inv ≫ (Sections.base K).appTop) r
  rw [← Scheme.comp_appTop, over_base, Scheme.comp_appTop, Scheme.ΓSpecIso_inv_naturality_assoc]

theorem inside (i : Side.{u}) {U : (Z₀).Opens} (h : U ≤ (chartMap k i).opensRange) :
    (π₀) ⁻¹ᵁ U ≤ (chartMap K i).opensRange := by
  rw [← preimage k φ i]
  exact fun _ hx => h hx

end

section
variable [CharZero k]

private def frame (A : Bundle k) : trivial k ≅ A :=
  (fullyFaithful k).preimageIso (Classical.choice
    (show Nonempty ((forgetLine k).obj (trivial k) ≅ (forgetLine k).obj A) from by
      obtain ⟨v,_⟩ := horizontal_trivial A.line A.law
      exact ⟨v⟩))

private def basis (A : Bundle k) : A.source ≅ 𝒪 Z₀ :=
  (forgetLine k).mapIso (frame A).symm

private def lifted (A : Bundle k) : (pull π₀).obj A.source ≅ 𝒪 Z₁ :=
  (pull π₀).mapIso (basis A) ≪≫ pullUnitIso π₀

/-- Use a horizontal basis to put the relative connection on the
actual pulled-back sheaf. The frame has no role in the underlying map. -/
def object (A : Bundle k) : Bundle K where
  source := (pull π₀).obj A.source
  target := Ω₁
  d := (F₁).map (lifted φ A).hom ≫ plain
  line := GLCProjectiveDegree.isLine_of_frames
    (D := GLCProjectiveGlobal.restrict ((pull π₀).obj A.source))
    (fun i => (pull (chartMap K i)).mapIso (lifted φ A) ≪≫ pullUnitIso _)
  law := by
    obtain ⟨b,hb,lb⟩ := (trivial K).law
    refine ⟨_,GLCAffineCartier.Recovery.tensor_second (lifted φ A) b hb,?_⟩
    intro U r x
    change (trivial K).d.val.app (op U) ((lifted φ A).hom.val.app (op U) (r • x)) = _
    rw [map_smul]
    exact lb U r _

variable [CharZero K]
def extend : Bundle k ⥤ Bundle K where
  obj := object φ
  map {A B} f := (complete (A := object φ A) (B := object φ B) ((pull π₀).map f.base)).exists.choose
  map_id A := by
    apply arrow_ext
    exact ((complete (A := object φ A) (B := object φ A) ((pull π₀).map (𝟙 A.source))).exists.choose_spec).trans
      ((pull π₀).map_id _)
  map_comp {A B C} f g := by
    apply arrow_ext
    have h (M N : Bundle k) (u : M ⟶ N) :=
      (complete (A := object φ M) (B := object φ N) ((pull π₀).map u.base)).exists.choose_spec
    exact (h A C (f ≫ g)).trans (((pull π₀).map_comp f.base g.base).trans
      (congrArg₂ (fun a b => a ≫ b) (h A B f).symm (h B C g).symm))

theorem extend_map {A B : Bundle k} (f : A ⟶ B) :
    ((extend φ).map f).base = (pull π₀).map f.base :=
  (complete (A := object φ A) (B := object φ B) ((pull π₀).map f.base)).exists.choose_spec

end

section
open GLCAffineTildeFunctor GLCAffineCokernel
open GLCAffineTildeHomEquiv (numeratorMap)
open GLCAffineFractions (presentation of_presentation)

local notation "S₀" => Spec (CommRingCat.of k)
local notation "G₀" => globalSections k
local notation "P₀" => pull (RigidLine.point k)

/-- The unit sends a vector to its actual global numerator. -/
def numeratorIso (k : Type u) [Field k] :
    𝟭 (ModuleCat.{u} k) ≅ tildeFunctor k ⋙ globalSections k :=
  NatIso.ofComponents (fun M =>
    (LinearEquiv.ofBijective (numeratorMap M).hom
      (GLCAffineCartier.Full.numerator_bijective M)).toModuleIso)
    (by
      intro M N f
      apply ConcreteCategory.hom_ext
      intro x
      exact (GLCAffineTildeMap.onSections_const f.hom ⊤ x 1
        (fun _ _ => Submonoid.one_mem _)).symm)

variable [CharZero k]

private theorem fractions (A : Bundle k) :
    GLCAffineFractions.Fractions ((P₀).obj A.source) := by
  let e : (P₀).obj A.source ≅ 𝒪 S₀ :=
    (P₀).mapIso (basis A) ≪≫ pullUnitIso _
  exact of_presentation _ ((GLCAffineTildeUnit.sheafIso (R := k)) ≪≫ e.symm)

/-- Canonical evaluation from the tilde of sections of the actual fiber. -/
def evaluateFiber (k : Type u) [Field k] [CharZero k] :
    fiber k ⋙ tildeFunctor k ≅ forgetLine k ⋙ pull (RigidLine.point k) :=
  NatIso.ofComponents (fun A => presentation _ (fractions A))
    (fun {A B} f => GLCAffineFractions.natural _ (fractions A) (fractions B)
      ((pull (RigidLine.point k)).map f.base))

end

section
open GLCAffineTildeFunctor GLCAffineCokernel GLCAffinePullbackNatural
open CategoryTheory.Functor
variable [CharZero k] [CharZero K]

def forgetIso : extend φ ⋙ forgetLine K ≅ forgetLine k ⋙ pull π₀ :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B f
    rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact extend_map φ f)

/-- The underlying module on Spec K is identified by the actual
commutative square of scheme pullbacks at the origin. -/
def geometricFiber :
    (extend φ ⋙ forgetLine K) ⋙ pull (RigidLine.point K) ≅
      (fiber k ⋙ tildeFunctor k) ⋙ pull σ₀ :=
  isoWhiskerRight (forgetIso φ) (pull (RigidLine.point K)) ≪≫
    isoWhiskerLeft (forgetLine k) (GLCAffineCechBaseChange.turn (point_square φ)) ≪≫
    isoWhiskerRight (evaluateFiber k).symm (pull σ₀)

variable [Algebra k K]
local notation "α₀" => algebraMap k K

/-- Scalar extension uses the canonical affine mate on associated modules.
Both outer legs are the ordinary fiber functors with the origin fixed. -/
def fiberComparison :
    extend α₀ ⋙ fiber K ≅ fiber k ⋙ tensorFunctor k K :=
  isoWhiskerRight (geometricFiber α₀) (globalSections K) ≪≫
    isoWhiskerRight (isoWhiskerLeft (fiber k)
      (pullToTensorNatIso (R := k) (S := K))) (globalSections K) ≪≫
    isoWhiskerLeft (fiber k ⋙ tensorFunctor k K) (numeratorIso K).symm

open scoped TensorProduct
theorem horizontal_tmul {A B : Bundle k} (f : A ⟶ B) (r : K)
    (x : (fiber k).obj A) :
    (fiber K).map ((extend α₀).map f)
      ((fiberComparison (k := k) (K := K)).inv.app A (r ⊗ₜ[k] x)) =
      (fiberComparison (k := k) (K := K)).inv.app B (r ⊗ₜ[k] (fiber k).map f x) :=
  (ConcreteCategory.congr_hom ((fiberComparison (k := k) (K := K)).inv.naturality f)
    (r ⊗ₜ[k] x)).symm

end

section
open GLCSchemeModuleScalar (scalar pullUnitIso_scalar)
variable [CharZero k] [CharZero K]

theorem unit_square (a : Aut (trivial k)) :
    ((extend φ).map a.hom).base ≫ (pullUnitIso π₀).hom =
      (pullUnitIso π₀).hom ≫ scalar (Sections.baseScalars K (φ (autUnits k a).val)) := by
  let r := RigidLine.coordEnd Z₀ a.hom.base
  have h : scalar (Sections.baseScalars k (autUnits k a).val) = a.hom.base := by
    change scalar (Sections.baseScalars k (evaluate r)) = _
    rw [constant_evaluate]
    exact (RigidLine.coordEnd Z₀).symm_apply_apply _
  rw [extend_map, ← h, pullUnitIso_scalar, change_constant]

def unitCoordinate :
    ModuleCat.of K K ≅ (fiber K).obj ((extend φ).obj (trivial k)) :=
  unitFiber ≪≫ (atZero K).mapIso (pullUnitIso π₀).symm

theorem unit_action (a : Aut (trivial k)) (x : K) :
    (fiber K).map ((extend φ).map a.hom) ((unitCoordinate φ).hom x) =
      (unitCoordinate φ).hom (x * φ (autUnits k a).val) := by
  let t := (atZero K).mapIso (pullUnitIso π₀)
  let r := Sections.baseScalars K (φ (autUnits k a).val)
  have eq : (fiber K).map ((extend φ).map a.hom) ≫ t.hom =
      t.hom ≫ (atZero K).map (scalar r) :=
    ((atZero K).map_comp _ _).symm.trans
      ((congrArg (atZero K).map (unit_square φ a)).trans ((atZero K).map_comp _ _))
  have u (s : K) : t.hom ((unitCoordinate φ).hom s) = unitFiber.hom s :=
    ConcreteCategory.congr_hom (show (unitCoordinate φ).hom ≫ t.hom = unitFiber.hom by
      change (unitFiber.hom ≫ t.inv) ≫ t.hom = _
      rw [Category.assoc,t.inv_hom_id,Category.comp_id]) s
  apply (ConcreteCategory.bijective_of_isIso t.hom).1
  refine (ConcreteCategory.congr_hom eq ((unitCoordinate φ).hom x)).trans ?_
  change (atZero K).map (scalar r) (t.hom ((unitCoordinate φ).hom x)) = _
  rw [u,u,scalar_eval,evaluate_constant]

end

section
private theorem chart_map (i : Side.{u}) (U : (Z₀).Opens) (h : U ≤ (chartMap k i).opensRange)
    (p : k[X]) (l : Spec (CommRingCat.of K[X]) ⟶ model k)
    (hl : Spec.map (CommRingCat.ofHom (mapRingHom φ)) ≫ chartMap k i = l) :
    l.app U (parameter i U h p) = GLCAffineCartier.Forms.poly (k := K) (l ⁻¹ᵁ U) (p.map φ) := by
  subst l
  let g := Spec.map (CommRingCat.ofHom (mapRingHom φ))
  change g.app _ ((chartMap k i).app U _) = _
  rw [parameter_chart]
  apply Subtype.ext
  funext x
  exact Localization.localRingHom_to_map (x.1.asIdeal.comap (mapRingHom φ))
    x.1.asIdeal (mapRingHom φ) rfl p

theorem change_parameter (i : Side.{u}) (U : (Z₀).Opens)
    (h : U ≤ (chartMap k i).opensRange) (p : k[X]) :
    (π₀).app U (parameter (k := k) i U h p) =
      parameter (k := K) i ((π₀) ⁻¹ᵁ U) (inside φ i h) (p.map φ) := by
  apply (ringChart (k := K) i _ (inside φ i h)).injective
  change (chartMap K i).app _ _ = (chartMap K i).app _ _
  rw [parameter_chart]
  exact chart_map φ i U h p (chartMap K i ≫ π₀) (chart_coefficients k φ i).symm

end

section
private def alongHom {N : (model K).Modules} (d : Relative K N) (g : model K ⟶ model k)
    (h : ∀ (i : Side.{u}) (U : (model k).Opens) (hu : U ≤ (chartMap k i).opensRange)
      (c : k), d.app (g ⁻¹ᵁ U) (g.app U (parameter i U hu (C c))) = 0) :
    Relative k ((push g).obj N) where
  app U := (d.app (g ⁻¹ᵁ U)).comp (g.app U).hom.toAddMonoidHom
  res {U V} i x := by
    let j := (TopologicalSpace.Opens.map g.base).map i
    have w : g.app V ((Z₀).presheaf.map i.op x) =
        (Z₁).presheaf.map j.op (g.app U x) := ConcreteCategory.congr_hom (g.naturality i.op) x
    exact (congrArg (d.app (g ⁻¹ᵁ V)) w).trans (d.res j (g.app U x))
  mul U x y :=
    (congrArg (d.app (g ⁻¹ᵁ U)) (map_mul (g.app U).hom x y)).trans (d.mul _ _ _)
  constant i U hu x c hc := by
    have e : x = parameter i U hu (C c) :=
      (ringChart i U hu).injective (hc.trans (parameter_chart i U hu _).symm)
    subst x
    exact h i U hu c

/-- The relative derivative upstairs restricted along the actual coefficient map. -/
def along : Relative k ((push π₀).obj Ω₁) :=
  alongHom (k := k) δ₁ π₀ (by
    intro i U h c
    rw [change_parameter,map_C]
    exact (δ₁).constant i _ (inside φ i h) _ (φ c)
      (parameter_chart (k := K) i _ (inside φ i h) (C (φ c))))

def formsMate : Ω₀ ⟶ (push π₀).obj Ω₁ :=
  (signed_universal (along φ)).exists.choose

theorem formsMate_d (U : (Z₀).Opens) (x : Γ(Z₀,U)) :
    (formsMate φ).val.app (op U) ((δ₀).app U x) =
      (δ₁).app ((π₀) ⁻¹ᵁ U) ((π₀).app U x) :=
  (signed_universal (along φ)).exists.choose_spec U x

def formsMap : (pull π₀).obj Ω₀ ⟶ Ω₁ :=
  ((schemeAdj π₀).homEquiv _ _).symm (formsMate φ)

theorem formsMap_mate :
    (schemeAdj π₀).homEquiv _ _ (formsMap φ) = formsMate φ :=
  Equiv.apply_symm_apply _ _

end

section
local notation "M₁" => (pull π₀).obj Ω₀

private def chartFrame (i : Side.{u}) :
    (pull (chartMap K i)).obj M₁ ≅ 𝒪 (Spec (CommRingCat.of K[X])) :=
  let a := Spec.map (CommRingCat.ofHom (mapRingHom φ))
  let e := GLCProjectiveGlobal.chartIso k (-2) i ≪≫ GLCProjectiveDegree.standard k (-2) i
  (GLCAffineCechBaseChange.turn (chart_coefficients k φ i)).app Ω₀ ≪≫
    (pull a).mapIso e ≪≫ pullUnitIso a

private def localBasis (i : Side.{u}) (U : (Z₁).Opens)
    (h : U ≤ (chartMap K i).opensRange) :
    Sec M₁ U ≃ₗ[Γ(Z₁,U)] Γ(Z₁,U) :=
  let e := ringChart i U h
  let g := (AFrame.leg (chartMap K i) (chartFrame φ i)).val.app (op U)
  LinearEquiv.ofBijective
    (show Sec M₁ U →ₗ[Γ(Z₁,U)] Γ(Z₁,U) from
    { toFun := e.symm ∘ g
      map_add' := by intro x y; simp only [Function.comp_apply, map_add]
      map_smul' := by
        intro r x
        change e.symm (g (r • x)) = r * e.symm (g x)
        rw [map_smul]
        exact (map_mul e.symm (e r) (g x)).trans
          (congrArg (fun t => t * e.symm (g x)) (e.symm_apply_apply r)) })
    (e.symm.bijective.comp (AFrame.leg_bijective _ _ _ h))

private theorem generator_test {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] R) (f : M →ₗ[R] N) (x : M)
    (hf : Function.Bijective (fun a : R => a • f x)) : Function.Bijective f := by
  have aux (y : M) : e x • f y = e y • f x := by
    rw [← map_smul,← map_smul]
    apply congrArg f
    apply e.injective
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  constructor
  · intro y z h
    apply e.injective
    exact hf.1 (((aux y).symm.trans (congrArg (fun t => e x • t) h)).trans (aux z))
  · intro y
    obtain ⟨a,rfl⟩ := hf.2 y
    exact ⟨a • x, map_smul f a x⟩

end

section
local notation "M₁" => (pull π₀).obj Ω₀


section
open KaehlerDifferential

/-- Restrict a polynomial coordinate through the isomorphism on chart opens. -/
theorem coordinate_restrict (a : Side.{u}) {U V : (Z₀).Opens}
    (i : V ⟶ U) (hu : U ≤ (chartMap k a).opensRange) (hv : V ≤ (chartMap k a).opensRange)
    (p : k[X]) :
    (Z₀).presheaf.map i.op (parameter a U hu p) = parameter a V hv p := by
  apply (ringChart a V hv).injective
  change (chartMap k a).app V _ = (chartMap k a).app V _
  rw [parameter_chart]
  refine (ConcreteCategory.congr_hom ((chartMap k a).naturality i.op) _).trans ?_
  change (Spec (CommRingCat.of k[X])).presheaf.map _ ((chartMap k a).app U _) = _
  rw [parameter_chart]
  rfl

/-- The public polynomial formula reads dX as +1 or −1, so it generates
the signed line on either chart, including after restriction. -/
theorem differential_basis (a : Side.{u}) (U : (Z₀).Opens)
    (h : U ≤ (chartMap k a).opensRange) :
    Function.Bijective (fun r : Γ(Z₀,U) => r • (δ₀).app U (parameter a U h X)) := by
  apply (Function.Bijective.of_comp_iff'
    (localCoord (normalize _ (chart_compatible k (-2))) a U h).bijective _).mp
  simp only [Function.comp_def, map_smul, signed_polynomial, smul_eq_mul]
  cases a
  · simp only [Forms.frame, polynomialEquiv_D, derivative_X, map_one, mul_one]
    exact Function.bijective_id
  · simp only [Forms.frame, LinearEquiv.trans_apply, polynomialEquiv_D, derivative_X,
      LinearEquiv.neg_apply, map_neg, map_one, mul_neg, mul_one]
    exact neg_involutive.bijective

end

theorem formsMap_isIso : IsIso (formsMap φ) := by
  apply GLCAffineCartier.Signed.patch_iso (GLCAffineCartier.Forms.atlas K)
  rintro U ⟨i,h⟩
  let V := (chartMap k i).opensRange
  let W := (π₀) ⁻¹ᵁ V
  have hw : W ≤ (chartMap K i).opensRange := inside φ i le_rfl
  let j : U ⟶ W := homOfLE (by unfold W V; rw [preimage]; exact h)
  let x := (δ₀).app V (parameter i V le_rfl X)
  let y : Sec M₁ W := ((schemeAdj π₀).unit.app Ω₀).val.app (op V) x
  have hy : (formsMap φ).val.app (op W) y = (δ₁).app W (parameter i W hw X) := by
    have e : (formsMap φ).val.app (op W) y = (formsMate φ).val.app (op V) x :=
      congrArg (fun g : Ω₀ ⟶ (push π₀).obj Ω₁ => g.val.app (op V) x) (formsMap_mate φ)
    rw [e]
    unfold x
    rw [formsMate_d,change_parameter,map_X]
  refine generator_test (localBasis φ i U h) ((formsMap φ).val.app (op U)).hom
    ((M₁).val.map j.op y) ?_
  have he : (formsMap φ).val.app (op U) ((M₁).val.map j.op y) =
      (δ₁).app U (parameter i U h X) := by
    rw [PresheafOfModules.naturality_apply,hy,← (δ₁).res,coordinate_restrict i j hw h]
  change Function.Bijective (fun a : Γ(Z₁,U) =>
    a • (formsMap φ).val.app (op U) ((M₁).val.map j.op y))
  rw [he]
  exact differential_basis i U h

end

section
variable [CharZero k] (A : Bundle k)

private def originalForms : A.target ≅ Ω₀ where
  hom := (frame A).inv.form
  inv := (frame A).hom.form
  hom_inv_id := congrArg (fun f : A ⟶ A => f.form) (frame A).inv_hom_id
  inv_hom_id := congrArg (fun f : trivial k ⟶ trivial k => f.form) (frame A).hom_inv_id

private theorem basis_square (U : (Z₀).Opens) (x : Sec A.source U) :
    (originalForms A).hom.val.app (op U) (A.d.val.app (op U) x) =
      (δ₀).app U ((basis A).hom.val.app (op U) x) :=
  congrArg (fun f : underlying A.source ⟶ underlying Ω₀ => f.val.app (op U) x)
    (frame A).inv.square

private theorem source_square :
    (schemeAdj π₀).unit.app A.source ≫ (push π₀).map (lifted φ A).hom =
      (basis A).hom ≫ toPushUnit π₀ := by
  change (schemeAdj π₀).homEquiv _ _ ((pull π₀).map (basis A).hom ≫ (pullUnitIso π₀).hom) = _
  rw [Adjunction.homEquiv_naturality_left,
    show (schemeAdj π₀).homEquiv _ _ (pullUnitIso π₀).hom = toPushUnit π₀ from
      pullUnitIso_transpose _]

/-- Identify the pullback of the original tensor target with the
chosen tensor target on the new scheme. -/
def targetIso : (pull π₀).obj A.target ≅ (object φ A).target :=
  letI := formsMap_isIso φ
  (pull π₀).mapIso (originalForms A) ≪≫ asIso (formsMap φ)

theorem target_mate :
    (schemeAdj π₀).homEquiv _ _ (targetIso φ A).hom =
      (originalForms A).hom ≫ formsMate φ := by
  change (schemeAdj π₀).homEquiv _ _ ((pull π₀).map _ ≫ formsMap φ) = _
  rw [Adjunction.homEquiv_naturality_left,formsMap_mate]

/-- The pulled-back connection agrees on every old section, in the
target identified by the actual relative differential comparison. -/
theorem chain_rule (U : (Z₀).Opens) (x : Sec A.source U) :
    ((schemeAdj π₀).homEquiv _ _ (targetIso φ A).hom).val.app (op U)
      (A.d.val.app (op U) x) =
    (object φ A).d.val.app (op ((π₀) ⁻¹ᵁ U))
      (((schemeAdj π₀).unit.app A.source).val.app (op U) x) := by
  rw [target_mate]
  have h : (lifted φ A).hom.val.app (op ((π₀) ⁻¹ᵁ U))
      (((schemeAdj π₀).unit.app A.source).val.app (op U) x) =
      (π₀).app U ((basis A).hom.val.app (op U) x) :=
    (congrArg (fun g : A.source ⟶ (push π₀).obj (𝒪 Z₁) =>
      g.val.app (op U) x) (source_square φ A)).trans (toPushUnit_app _ _ _)
  change (formsMate φ).val.app (op U)
    ((originalForms A).hom.val.app (op U) (A.d.val.app (op U) x)) =
    (δ₁).app _ ((lifted φ A).hom.val.app (op ((π₀) ⁻¹ᵁ U)) _)
  rw [basis_square, formsMate_d, h]

end

section
variable [CharZero k] (A : Bundle k)

private theorem cancel_square {M : (model k).Modules} (g h : A.target ⟶ M)
    (w : ∀ U (x : Sec A.source U), g.val.app (op U) (A.d.val.app (op U) x) =
      h.val.app (op U) (A.d.val.app (op U) x)) : g = h := by
  apply (cancel_epi (originalForms A).inv).mp
  let d := GLCAffineCartier.Signed.transportD ((originalForms A).inv ≫ h) δ₀
  apply (signed_universal d).unique
  · intro U r
    have e : (originalForms A).inv.val.app (op U) ((δ₀).app U r) =
        A.d.val.app (op U) ((frame A).hom.base.val.app (op U) r) :=
      congrArg (fun f : underlying (𝒪 Z₀) ⟶ underlying A.target =>
        f.val.app (op U) r) (frame A).hom.square
    change g.val.app (op U) ((originalForms A).inv.val.app (op U) _) =
      h.val.app (op U) ((originalForms A).inv.val.app (op U) _)
    rw [e,w]
  · exact fun _ _ => rfl

variable [CharZero K] {A B : Bundle k}

/-- Both sides of the horizontal square are geometric pullbacks.
The comparison on forms is the one characterized by the chain rule. -/
theorem target_natural (f : A ⟶ B) :
    (pull π₀).map f.form ≫ (targetIso φ B).hom =
      (targetIso φ A).hom ≫ ((extend φ).map f).form := by
  apply ((schemeAdj π₀).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  apply cancel_square A
  intro U x
  let V := (π₀) ⁻¹ᵁ U
  let y := ((schemeAdj π₀).unit.app A.source).val.app (op U) x
  let t := (extend φ).map f
  have e : f.form.val.app (op U) (A.d.val.app (op U) x) =
      B.d.val.app (op U) (f.base.val.app (op U) x) :=
    congrArg (fun u : underlying A.source ⟶ underlying B.target => u.val.app (op U) x) f.square
  have n : ((schemeAdj π₀).unit.app B.source).val.app (op U) (f.base.val.app (op U) x) =
      t.base.val.app (op V) y := by
    unfold t
    rw [extend_map]
    exact congrArg (fun u : A.source ⟶ (push π₀).obj ((pull π₀).obj B.source) =>
      u.val.app (op U) x) ((schemeAdj π₀).unit.naturality f.base)
  change ((schemeAdj π₀).homEquiv _ _ (targetIso φ B).hom).val.app (op U)
      (f.form.val.app (op U) (A.d.val.app (op U) x)) =
    t.form.val.app (op V) (((schemeAdj π₀).homEquiv _ _ (targetIso φ A).hom).val.app (op U)
      (A.d.val.app (op U) x))
  rw [e,chain_rule,chain_rule,n]
  exact (congrArg (fun u : underlying (object φ A).source ⟶ underlying (object φ B).target =>
    u.val.app (op V) y) t.square).symm

end

end
end GLCProjectiveGlobal.Origin.Change
