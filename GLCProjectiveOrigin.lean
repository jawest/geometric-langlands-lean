import GLCTwoChartReverseDescent
import GLCAffineCartierCanonicalTensor
import Mathlib.CategoryTheory.Core
import GLCProjectiveRigidLineScalar
import GLCProjectiveRigidLineGlobal

/-!
## Fiber at the origin of the split two-chart line

Here the base is a field of characteristic zero. We use the ordinary
signed relative connection on the glued scheme. Objects carry neither
chart frames nor an infinitesimal reduction. The map on the tensor
target in a horizontal square is forced by its map of lines.
-/

namespace GLCProjectiveGlobal.Origin
open CategoryTheory AlgebraicGeometry Opposite GLCSchemeModulePullback
open GLC1.ProjectiveLine TwoChart Equalizer Cohomology
open GLCAffineCartier.Regular
open GLCAffineCartier.Forms (Relative Bilinear IsTensor)
open GLCSchemeModuleScalar (scalar scalar_atOne scalar_app pullUnitIso_scalar)
open Polynomial
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000
set_option maxRecDepth 1000
set_option synthInstance.maxHeartbeats 100000
set_option quotPrecheck false
variable {k : Type u} [Field k]
local notation "Z₀" => model k
local notation "K₀" => Spec (CommRingCat.of k)
local notation:max "𝒪" X:max => SheafOfModules.unit (Scheme.ringCatSheaf X)
local notation "Ω₀" => sheaf k (-2)
local notation "δ₀" => signedDifferential (k := k)
local notation "F₀" => SheafOfModules.toSheaf (Z₀).ringCatSheaf
local notation "P₀" => RigidLine.point k
local notation "G₀" => GLCAffineCokernel.globalSections k
local notation "V₀" => ModuleCat.of k k

section
/-- Unframed lines with a connection, allowing any representing tensor target. -/
structure Bundle (k : Type u) [Field k] where
  source : (model k).Modules
  target : (model k).Modules
  d : underlying source ⟶ underlying target
  line : Line source
  law : IsConnection d

/-- The commutative square is in abelian sheaves. Both vertical maps are
module maps. The form map will be uniquely determined by the source map. -/
structure Arrow (A B : Bundle k) where
  base : A.source ⟶ B.source
  form : A.target ⟶ B.target
  square : A.d ≫ (F₀).map form = (F₀).map base ≫ B.d

instance bundleCategory : Category (Bundle k) where
  Hom := Arrow
  id A := ⟨𝟙 _,𝟙 _,by simp⟩
  comp f g := ⟨f.base ≫ g.base, f.form ≫ g.form, by
    rw [Functor.map_comp,Functor.map_comp,← Category.assoc,f.square,
      Category.assoc,g.square,Category.assoc]⟩
  id_comp f := by cases f; simp
  comp_id f := by cases f; simp
  assoc f g h := by cases f; cases g; cases h; simp

def forgetLine (k : Type u) [Field k] : Bundle k ⥤ (model k).Modules where
  obj A := A.source
  map f := f.base

private def unitPair : Bilinear Ω₀ (𝒪 Z₀) Ω₀ where
  app U := (LinearMap.lsmul Γ(Z₀,U) (Sec Ω₀ U)).flip
  res i w r := (Ω₀).val.map_smul i.op r w

private theorem unit_tensor : IsTensor (unitPair (k := k)) := by
  apply GLCAffineCartier.Forms.tensor_of_frames (GLCAffineCartier.Forms.atlas k)
  rintro U ⟨a,ha⟩
  let e := localCoord (normalize _ (chart_compatible k (-2))) a U ha
  let w := e.symm 1
  have h : (fun r : Γ(Z₀,U) => r • w) = e.symm := by
    funext r
    unfold w
    rw [← map_smul,smul_eq_mul,mul_one]
  have b : Function.Bijective (fun r : Γ(Z₀,U) => r • w) := h.symm ▸ e.symm.bijective
  exact ⟨w,b,b⟩

/-- The actual structure module, with its signed universal differential. -/
def trivial (k : Type u) [Field k] : Bundle k where
  source := 𝒪 (model k)
  target := sheaf k (-2)
  d := plain
  line := GLCProjectiveDegree.isLine_of_frames (D := GLCProjectiveGlobal.restrict (𝒪 (model k)))
    (fun a => pullUnitIso (chartMap k a))
  law := ⟨unitPair, unit_tensor, fun U a x => signedDifferential.mul U a x⟩

private theorem cancel_plain {N : (model k).Modules} {a b : Ω₀ ⟶ N}
    (e : plain ≫ (F₀).map a = plain ≫ (F₀).map b) : a = b := by
  let δ := GLCAffineCartier.Signed.transportD b δ₀
  apply (signed_universal δ).unique
  · intro U x
    exact congrArg (fun t : underlying (𝒪 Z₀) ⟶ underlying N => t.val.app (op U) x) e
  · exact fun _ _ => rfl

end

section
/-- Global sections after the scheme-module pullback along the actual
zero point Spec k → Spec k[X] → model k. -/
def atZero (k : Type u) [Field k] : (model k).Modules ⥤ ModuleCat.{u} k :=
  pull (RigidLine.point k) ⋙ GLCAffineCokernel.globalSections k

def evaluate : Γ(Z₀,⊤) →+* k :=
  ((P₀).appTop ≫ (Scheme.ΓSpecIso (.of k)).hom).hom

theorem evaluate_chart (x : Γ(Z₀,⊤)) :
    evaluate x = eval 0 (Sections.chartScalar k Side.zero x) := by
  let q := CommRingCat.ofHom (evalRingHom (0 : k))
  change ((chartMap k Side.zero).appTop ≫ (Spec.map q).appTop ≫
    (Scheme.ΓSpecIso (.of k)).hom) x = _
  rw [Scheme.ΓSpecIso_naturality]
  rfl

theorem evaluate_constant (r : k) : evaluate (Sections.baseScalars k r) = r := by
  rw [evaluate_chart, Sections.chartScalar_base, eval_C]

theorem constant_evaluate (x : Γ(Z₀,⊤)) : Sections.baseScalars k (evaluate x) = x := by
  apply RigidLine.point_inj k
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).hom).1
  exact evaluate_constant _

def constants (k : Type u) [Field k] : k ≃+* Γ(model k,⊤) :=
  RingEquiv.ofRingHom (Sections.baseScalars k) evaluate
    (RingHom.ext constant_evaluate) (RingHom.ext evaluate_constant)

private def fieldSections :
    ModuleCat.of k k ≅ (GLCAffineCokernel.globalSections k).obj
      (𝒪 (Spec (CommRingCat.of k))) :=
  let g : V₀ →ₗ[k] (G₀).obj (𝒪 K₀) :=
    { toFun := fun r => (Scheme.ΓSpecIso (.of k)).inv r
      map_add' := by intro a b; exact map_add _ a b
      map_smul' := by intro a b; exact map_mul (Scheme.ΓSpecIso (.of k)).inv.hom a b }
  (LinearEquiv.ofBijective g (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (.of k)).inv)).toModuleIso

def unitFiber : V₀ ≅ (atZero k).obj (𝒪 Z₀) :=
  fieldSections (k := k) ≪≫ (G₀).mapIso (pullUnitIso P₀).symm

theorem scalar_eval (r : Γ(Z₀,⊤)) (x : k) :
    (atZero k).map (scalar r) (unitFiber.hom x) = unitFiber.hom (x * evaluate r) := by
  let e := (G₀).mapIso (pullUnitIso P₀)
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  have h : (atZero k).map (scalar r) ≫ e.hom = e.hom ≫ (G₀).map (scalar ((P₀).appTop r)) := by
    exact ((G₀).map_comp _ _).symm.trans ((congrArg (G₀).map
      (pullUnitIso_scalar P₀ r)).trans ((G₀).map_comp _ _))
  have t (z : k) : e.hom (unitFiber.hom z) = (fieldSections (k := k)).hom z :=
    ConcreteCategory.congr_hom (show unitFiber.hom ≫ e.hom = (fieldSections (k := k)).hom by
      change ((fieldSections (k := k)).hom ≫ e.inv) ≫ e.hom = _
      rw [Category.assoc, e.inv_hom_id,Category.comp_id]) z
  refine (ConcreteCategory.congr_hom h (unitFiber.hom x)).trans ?_
  change (G₀).map (scalar ((P₀).appTop r)) (e.hom (unitFiber.hom x)) = _
  rw [t,t]
  change (scalar ((P₀).appTop r)).val.app (op (⊤ : (K₀).Opens))
    ((Scheme.ΓSpecIso (.of k)).inv x) = (Scheme.ΓSpecIso (.of k)).inv (x * evaluate r)
  rw [scalar_app,map_mul]
  have he : (Scheme.ΓSpecIso (.of k)).inv (evaluate r) = (P₀).appTop r :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of k)).hom_inv_id _
  rw [he, show (homOfLE (le_top : (⊤ : (K₀).Opens) ≤ ⊤)).op = 𝟙 (op ⊤) from rfl,
    (K₀).presheaf.map_id]
  rfl

end

section
variable [CharZero k]

private theorem free (A : Bundle k) : Nonempty (𝒪 Z₀ ≅ A.source) := by
  obtain ⟨v, _⟩ := horizontal_trivial A.line A.law
  exact ⟨v⟩

private theorem no_forms (A : Bundle k) (x : Sec A.target ⊤) : x = 0 := by
  obtain ⟨_, f, _⟩ := horizontal_trivial A.line A.law
  have h : f.hom.val.app (op ⊤) x = 0 :=
    Sections.global_negative k (by decide : (-2 : ℤ) < 0) _
  rw [← iso_cancel f ⊤ x, h, map_zero]

private theorem horizontal_section (A : Bundle k) (x : Sec A.source ⊤)
    (U : (Z₀).Opens) :
    A.d.val.app (op U) (A.source.val.map (homOfLE (le_top : U ≤ ⊤)).op x) = 0 := by
  let i := homOfLE (le_top : U ≤ ⊤)
  refine (ConcreteCategory.congr_hom (A.d.val.naturality i.op) x).trans ?_
  change A.target.val.map i.op (A.d.val.app (op ⊤) x) = _
  rw [no_forms A (A.d.val.app (op ⊤) x), map_zero]

variable {A B : Bundle k}

private theorem form_unique (f : A.source ⟶ B.source) {g h : A.target ⟶ B.target}
    (hg : A.d ≫ (F₀).map g = (F₀).map f ≫ B.d)
    (hh : A.d ≫ (F₀).map h = (F₀).map f ≫ B.d) : g = h := by
  obtain ⟨v,t,ht⟩ := horizontal_trivial A.line A.law
  apply (cancel_epi t.inv).mp
  apply cancel_plain
  rw [← ht, Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc,Category.assoc,Category.assoc,← Functor.map_comp_assoc,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp, ← Functor.map_comp_assoc,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp, hg, hh]

theorem arrow_ext {f g : A ⟶ B} (e : f.base = g.base) : f = g := by
  have h := f.square
  rw [e] at h
  have t := form_unique (A := A) (B := B) g.base h g.square
  cases f
  cases g
  congr

private theorem tensor_lift (f : A.source ⟶ B.source)
    (a : Bilinear Ω₀ A.source A.target) (b : Bilinear Ω₀ B.source B.target)
    (ha : IsTensor a)
    (la : ∀ U (r : Γ(Z₀,U)) (x : Sec A.source U), A.d.val.app (op U) (r • x) =
      a.app U ((δ₀).app U r) x + r • (show Sec A.target U from A.d.val.app (op U) x))
    (lb : ∀ U (r : Γ(Z₀,U)) (x : Sec B.source U), B.d.val.app (op U) (r • x) =
      b.app U ((δ₀).app U r) x + r • (show Sec B.target U from B.d.val.app (op U) x)) :
    ∃ g : A.target ⟶ B.target, (A.d ≫ (F₀).map g = (F₀).map f ≫ B.d) ∧
      ∀ U w x, g.val.app (op U) (a.app U w x) = b.app U w (f.val.app (op U) x) := by
  obtain ⟨g,hg,_⟩ := ha B.target (GLCAffineCartier.Signed.onSecond b f)
  have pair : ∀ U w x, g.val.app (op U) (a.app U w x) =
      b.app U w (f.val.app (op U) x) := hg
  refine ⟨g,?_,pair⟩
  obtain ⟨e⟩ := free A
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  let i := homOfLE (le_top : U.unop ≤ ⊤)
  let t := e.hom.val.app (op ⊤) (1 : Γ(Z₀,⊤))
  let y : Sec A.source U.unop := A.source.val.map i.op t
  have hy : y = e.hom.val.app U (1 : Γ(Z₀,U.unop)) := by
    unfold y t
    rw [← PresheafOfModules.naturality_apply]
    exact congrArg (e.hom.val.app U) (map_one ((Z₀).presheaf.map i.op).hom)
  let r : Γ(Z₀,U.unop) := e.inv.val.app U x
  have h : r • y = x := by
    rw [hy]
    refine ((e.hom.val.app U).hom.map_smul r (1 : Γ(Z₀,U.unop))).symm.trans ?_
    change e.hom.val.app U (show Γ(Z₀,U.unop) from r * 1) = x
    rw [mul_one]
    exact iso_cancel e.symm U.unop x
  have ha' : A.d.val.app U y = 0 := horizontal_section A t U.unop
  have hb' : B.d.val.app U (f.val.app U y) = 0 := by
    unfold y
    rw [PresheafOfModules.naturality_apply]
    exact horizontal_section B _ _
  change g.val.app U (A.d.val.app U x) = B.d.val.app U (f.val.app U x)
  rw [← h, la U.unop, map_smul, lb U.unop, ha', hb', smul_zero, smul_zero,
    add_zero, add_zero, pair]

end

section
local notation "E₀" => atZero k

private theorem unit_bijective :
    Function.Bijective (fun f : 𝒪 Z₀ ⟶ 𝒪 Z₀ => (E₀).map f) := by
  let t := RigidLine.coordEnd Z₀
  let e : V₀ ≅ (E₀).obj (𝒪 Z₀) := unitFiber
  have scale (f : 𝒪 Z₀ ⟶ 𝒪 Z₀) (x : k) :
      (E₀).map f (e.hom x) = e.hom (x * evaluate (t f)) := by
    have eq : scalar (t f) = f := t.symm_apply_apply f
    exact (congrArg (fun g => (E₀).map g (e.hom x)) eq).symm.trans (scalar_eval _ _)
  constructor
  · intro f g h
    have eq := (scale f 1).symm.trans ((congrArg (fun m : (E₀).obj (𝒪 Z₀) ⟶
      (E₀).obj (𝒪 Z₀) => m (e.hom 1)) h).trans (scale g 1))
    rw [one_mul,one_mul] at eq
    have ht : evaluate (t f) = evaluate (t g) :=
      (ConcreteCategory.bijective_of_isIso e.hom).1 eq
    apply t.injective
    exact (constant_evaluate _).symm.trans ((congrArg (Sections.baseScalars k) ht).trans
      (constant_evaluate _))
  · intro g
    let r : k := e.inv (g (e.hom 1))
    refine ⟨scalar (Sections.baseScalars k r), ?_⟩
    apply ConcreteCategory.hom_ext
    intro y
    obtain ⟨x,rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 y
    refine (scalar_eval _ x).trans ?_
    rw [evaluate_constant]
    have hr : e.hom r = g (e.hom 1) := ConcreteCategory.congr_hom e.inv_hom_id _
    have hx : e.hom x = (x : k) • e.hom 1 := by
      rw [← map_smul]
      exact congrArg e.hom (mul_one (x : k)).symm
    change e.hom ((x : k) • (show V₀ from r)) = g (e.hom x)
    rw [map_smul,hr,hx,map_smul]

/-- No choice of a basis enters the pullback functor. Isomorphisms to
the structure sheaf are used only in the proof of bijectivity. -/
theorem free_bijective {M N : (model k).Modules}
    (v : 𝒪 Z₀ ≅ M) (w : 𝒪 Z₀ ≅ N) :
    Function.Bijective (fun f : M ⟶ N => (E₀).map f) := by
  have e : (fun f : M ⟶ N => (E₀).map f) =
      (Iso.homCongr ((E₀).mapIso v) ((E₀).mapIso w)) ∘
        ((fun f : 𝒪 Z₀ ⟶ 𝒪 Z₀ => (E₀).map f) ∘ (Iso.homCongr v.symm w.symm)) := by
    funext f
    change (E₀).map f = (E₀).map v.inv ≫ (E₀).map (v.hom ≫ f ≫ w.inv) ≫ (E₀).map w.hom
    simp only [← Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [e]
  exact (Iso.homCongr _ _).bijective.comp (unit_bijective.comp (Iso.homCongr _ _).bijective)

end

section
variable [CharZero k] {A B : Bundle k}

/-- Every map of the underlying lines lifts uniquely to a horizontal
square, and its map on forms is forced by tensoring. -/
theorem complete (f : A.source ⟶ B.source) : ∃! u : A ⟶ B, u.base = f := by
  obtain ⟨a,ha,la⟩ := A.law
  obtain ⟨b,_,lb⟩ := B.law
  obtain ⟨g,hg,_⟩ := tensor_lift (A := A) (B := B) f a b ha la lb
  exact ⟨⟨f,g,hg⟩,rfl,fun _ h => arrow_ext h⟩

theorem tensor_map (u : A ⟶ B)
    (a : Bilinear Ω₀ A.source A.target) (b : Bilinear Ω₀ B.source B.target)
    (ha : IsTensor a)
    (la : ∀ U (r : Γ(Z₀,U)) (x : Sec A.source U), A.d.val.app (op U) (r • x) =
      a.app U ((δ₀).app U r) x + r • (show Sec A.target U from A.d.val.app (op U) x))
    (lb : ∀ U (r : Γ(Z₀,U)) (x : Sec B.source U), B.d.val.app (op U) (r • x) =
      b.app U ((δ₀).app U r) x + r • (show Sec B.target U from B.d.val.app (op U) x))
    (U : (Z₀).Opens) (w : Sec Ω₀ U) (x : Sec A.source U) :
    u.form.val.app (op U) (a.app U w x) = b.app U w (u.base.val.app (op U) x) := by
  obtain ⟨g,hg,pair⟩ := tensor_lift (A := A) (B := B) u.base a b ha la lb
  rw [form_unique (A := A) (B := B) u.base u.square hg]
  exact pair U w x

def fiber (k : Type u) [Field k] : Bundle k ⥤ ModuleCat.{u} k :=
  forgetLine k ⋙ atZero k

theorem fiber_bijective (A B : Bundle k) :
    Function.Bijective (fun f : A ⟶ B => (fiber k).map f) := by
  obtain ⟨v⟩ := free A
  obtain ⟨w⟩ := free B
  have b : Function.Bijective (fun u : A ⟶ B => u.base) :=
    ⟨fun _ _ e => arrow_ext e, fun f => (complete (A := A) (B := B) f).exists⟩
  exact (free_bijective v w).comp b

theorem fiber_rank (A : Bundle k) : Module.finrank k ((fiber k).obj A) = 1 := by
  obtain ⟨v⟩ := free A
  let e : V₀ ≅ (fiber k).obj A := unitFiber ≪≫ (atZero k).mapIso v
  exact e.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self k)

def oneDim (k : Type u) [Field k] : ObjectProperty (ModuleCat.{u} k) :=
  fun V => Module.finrank k V = 1

/-- Evaluation lands in the full category of one-dimensional vector spaces. -/
def fiberLine (k : Type u) [Field k] [CharZero k] : Bundle k ⥤ (oneDim k).FullSubcategory :=
  (oneDim k).lift (fiber k) fiber_rank

instance fiber_isEquivalence : (fiberLine k).IsEquivalence where
  faithful := ⟨fun {A B} _ _ h => (fiber_bijective A B).1 h⟩
  full := ⟨fun {A B} f => (fiber_bijective A B).2 f⟩
  essSurj := ⟨fun V => by
    have hv : Module.finrank k V.obj = 1 := V.property
    letI : Module.Finite k V.obj := Module.finite_of_finrank_pos (by rw [hv]; decide)
    let e := LinearEquiv.ofFinrankEq k V.obj ((Module.finrank_self k).trans hv.symm)
    exact ⟨trivial k, ⟨(oneDim k).isoMk (unitFiber.symm ≪≫ e.toModuleIso)⟩⟩⟩

def equivalence (k : Type u) [Field k] [CharZero k] :
    Bundle k ≌ (oneDim k).FullSubcategory :=
  (fiberLine k).asEquivalence

/-- Restrict the actual evaluation equivalence to isomorphisms. -/
def groupoid (k : Type u) [Field k] [CharZero k] :
    Core (Bundle k) ≌ Core (oneDim k).FullSubcategory :=
  (equivalence k).core

end

section
variable [CharZero k]

def fullyFaithful (k : Type u) [Field k] [CharZero k] :
    (forgetLine k).FullyFaithful where
  preimage {A B} f := (complete (A := A) (B := B) f).exists.choose
  map_preimage {A B} f := (complete (A := A) (B := B) f).exists.choose_spec
  preimage_map {A B} f := arrow_ext (complete (A := A) (B := B) f.base).exists.choose_spec

private def read : Aut (𝒪 Z₀) ≃* kˣ where
  toFun e := Units.map evaluate.toMonoidHom (RigidLine.unitValue e)
  invFun u := RigidLine.scalar (Units.map (Sections.baseScalars k).toMonoidHom u)
  left_inv e := by
    apply RigidLine.read_inj
    rw [RigidLine.read_scalar]
    exact Units.ext (constant_evaluate _)
  right_inv u := by
    let r := Units.map (Sections.baseScalars k).toMonoidHom u
    refine (congrArg (Units.map (evaluate (k := k)).toMonoidHom) (RigidLine.read_scalar r)).trans ?_
    apply Units.ext
    exact evaluate_constant u.val
  map_mul' e f := by
    apply Units.ext
    change evaluate (RigidLine.coordEnd Z₀ (f.hom ≫ e.hom)) =
      evaluate (RigidLine.coordEnd Z₀ e.hom) * evaluate (RigidLine.coordEnd Z₀ f.hom)
    rw [RigidLine.coord_comp,map_mul,mul_comm]

/-- Automorphisms are identified by their action at the origin, with no
choice of a scalar multiple of the unit section. -/
def autUnits (k : Type u) [Field k] [CharZero k] : Aut (trivial k) ≃* kˣ :=
  ((fullyFaithful k).autMulEquivOfFullyFaithful (trivial k)).trans (read (k := k))

theorem aut_eval (e : Aut (trivial k)) (x : k) :
    (fiber k).map e.hom (unitFiber.hom x) =
      unitFiber.hom (x * (autUnits k e).val) := by
  let r := RigidLine.coordEnd Z₀ e.hom.base
  have h : scalar r = e.hom.base := (RigidLine.coordEnd Z₀).symm_apply_apply _
  exact (congrArg (fun f : 𝒪 Z₀ ⟶ 𝒪 Z₀ => (atZero k).map f (unitFiber.hom x)) h).symm.trans
    (scalar_eval r x)

theorem aut_chart (e : Aut (trivial k)) (a : Side.{u}) :
    Sections.chartScalar k a (RigidLine.coordEnd Z₀ e.hom.base) =
      C (autUnits k e).val := by
  let r := RigidLine.coordEnd Z₀ e.hom.base
  exact (congrArg (Sections.chartScalar k a) (constant_evaluate r).symm).trans
    (Sections.chartScalar_base k a (evaluate r))

end

section
variable {A B : Bundle k}
private def globalHom (M : (model k).Modules) : (𝒪 Z₀ ⟶ M) ≃ Sec M ⊤ :=
  (SheafOfModules.unitHomEquiv M).trans (sectionsTop M)

/-- Evaluation of a global section by pulling back its map from the unit. -/
def value (A : Bundle k) (s : Sec A.source ⊤) : (fiber k).obj A :=
  (atZero k).map ((globalHom A.source).symm s) (unitFiber.hom 1)

private def coordinate (v : 𝒪 Z₀ ≅ A.source) : k ≃ₗ[k] (fiber k).obj A :=
  (unitFiber ≪≫ (atZero k).mapIso v).toLinearEquiv

private def sectionOf (v : 𝒪 Z₀ ≅ A.source) (r : k) : Sec A.source ⊤ :=
  v.hom.val.app (op ⊤) (Sections.baseScalars k r)

private theorem all_sections (v : 𝒪 Z₀ ≅ A.source) (s : Sec A.source ⊤) :
    ∃ r : k, sectionOf (A := A) v r = s := by
  refine ⟨evaluate (v.inv.val.app (op ⊤) s),?_⟩
  unfold sectionOf
  rw [constant_evaluate]
  exact iso_cancel v.symm ⊤ s

private theorem value_frame (v : 𝒪 Z₀ ≅ A.source) (r : k) :
    value A (sectionOf (A := A) v r) = coordinate (A := A) v r := by
  let t := Sections.baseScalars k r
  have h : (globalHom A.source).symm (sectionOf (A := A) v r) = scalar t ≫ v.hom := by
    apply (globalHom A.source).symm_apply_eq.mpr
    exact congrArg (v.hom.val.app (op ⊤)) (scalar_atOne t).symm
  unfold value
  rw [h, Functor.map_comp]
  change (atZero k).map v.hom ((atZero k).map (scalar t) (unitFiber.hom 1)) = _
  rw [scalar_eval, one_mul, evaluate_constant]
  rfl

theorem value_bijective [CharZero k] (A : Bundle k) : Function.Bijective (value A) := by
  obtain ⟨v⟩ := free A
  constructor
  · intro x y h
    obtain ⟨r,rfl⟩ := all_sections (A := A) v x
    obtain ⟨s,rfl⟩ := all_sections (A := A) v y
    rw [value_frame,value_frame] at h
    exact congrArg _ ((coordinate (A := A) v).injective h)
  · intro x
    obtain ⟨r,rfl⟩ := (coordinate (A := A) v).surjective x
    exact ⟨_,value_frame (A := A) v r⟩

theorem value_map (f : A ⟶ B) (s : Sec A.source ⊤) :
    (fiber k).map f (value A s) = value B (f.base.val.app (op ⊤) s) := by
  let u := (globalHom A.source).symm s
  have h : (globalHom B.source).symm (f.base.val.app (op ⊤) s) = u ≫ f.base := by
    apply (globalHom B.source).symm_apply_eq.mpr
    exact congrArg (f.base.val.app (op ⊤)) ((globalHom A.source).apply_symm_apply s).symm
  unfold value
  rw [h, Functor.map_comp]
  rfl

end

section
open GLCAffineCartier.Signed (precompose onSecond)
variable [CharZero k] {A B T : Bundle k}

private def mulPair : Bilinear (𝒪 Z₀) (𝒪 Z₀) (𝒪 Z₀) where
  app U := LinearMap.mul Γ(Z₀,U) Γ(Z₀,U)
  res {U _} i x y := map_mul ((Z₀).presheaf.map i.op).hom (show Γ(Z₀,U) from x) (show Γ(Z₀,U) from y)

/-- Tensor products of two global frames give global frames. We use a
retraction from the tensor universal property and commutativity of
endomorphisms of the structure module. -/
private theorem product_frame (b : Bilinear A.source B.source T.source) (hb : IsTensor b)
    (v : 𝒪 Z₀ ≅ A.source) (w : 𝒪 Z₀ ≅ B.source) :
    ∃ t : 𝒪 Z₀ ≅ T.source, ∀ r s : k,
      b.app ⊤ (sectionOf (A := A) v r) (sectionOf (A := B) w s) =
        sectionOf (A := T) t (r*s) := by
  let a := precompose v.inv (onSecond (mulPair (k := k)) w.inv)
  obtain ⟨g,hg,_⟩ := hb (𝒪 Z₀) a
  have eq (r s : k) :
      g.val.app (op ⊤) (b.app ⊤ (sectionOf (A := A) v r) (sectionOf (A := B) w s)) =
        Sections.baseScalars k (r*s) := by
    rw [hg, map_mul]
    exact congrArg₂ (fun x y : Γ(Z₀,⊤) => x*y)
      (iso_cancel v ⊤ (Sections.baseScalars k r)) (iso_cancel w ⊤ (Sections.baseScalars k s))
  let x := b.app ⊤ (sectionOf (A := A) v 1) (sectionOf (A := B) w 1)
  let f := (globalHom T.source).symm x
  have hfg : f ≫ g = 𝟙 _ := by
    apply (RigidLine.coordEnd Z₀).injective
    change g.val.app (op ⊤) (globalHom T.source f) = (1 : Γ(Z₀,⊤))
    unfold f
    rw [Equiv.apply_symm_apply]
    exact (eq 1 1).trans (by rw [one_mul, map_one])
  have hgf : g ≫ f = 𝟙 _ := by
    obtain ⟨u⟩ := free T
    have h : (u.hom ≫ g) ≫ (f ≫ u.inv) = (f ≫ u.inv) ≫ (u.hom ≫ g) := by
      apply (RigidLine.coordEnd Z₀).injective
      rw [RigidLine.coord_comp, RigidLine.coord_comp (f ≫ u.inv) (u.hom ≫ g), mul_comm]
    apply (cancel_epi u.hom).mp
    apply (cancel_mono u.inv).mp
    simpa only [Category.assoc, Iso.inv_hom_id_assoc,hfg,Category.comp_id,Category.id_comp,
      Iso.hom_inv_id] using h
  refine ⟨⟨f,g,hfg,hgf⟩,fun r s => ?_⟩
  have h := iso_cancel (show T.source ≅ 𝒪 Z₀ from ⟨g,f,hgf,hfg⟩) ⊤
    (b.app ⊤ (sectionOf (A := A) v r) (sectionOf (A := B) w s))
  exact h.symm.trans (congrArg (f.val.app (op ⊤)) (eq r s))

end

section
open scoped TensorProduct
variable [CharZero k] {A B T : Bundle k}
local notation:max "V[" a "]" => (fiber k).obj a

/-- The comparison is uniquely fixed by pulling back products of global
sections. No frame occurs in its specification. -/
theorem tensor_unique_at_origin (b : Bilinear A.source B.source T.source) (hb : IsTensor b) :
    ∃! e : (V[A] ⊗[k] V[B]) ≃ₗ[k] V[T], ∀ x y,
      e (value A x ⊗ₜ[k] value B y) = value T (b.app ⊤ x y) := by
  obtain ⟨v⟩ := free A
  obtain ⟨w⟩ := free B
  obtain ⟨t,ht⟩ := product_frame (A := A) (B := B) (T := T) b hb v w
  let e := ((TensorProduct.congr (coordinate (A := A) v).symm
    (coordinate (A := B) w).symm).trans (TensorProduct.lid k k)).trans (coordinate (A := T) t)
  have h : ∀ x y, e (value A x ⊗ₜ[k] value B y) = value T (b.app ⊤ x y) := by
    intro x y
    obtain ⟨r,rfl⟩ := all_sections (A := A) v x
    obtain ⟨s,rfl⟩ := all_sections (A := B) w y
    rw [ht,value_frame,value_frame,value_frame]
    simp only [e,LinearEquiv.trans_apply,TensorProduct.congr_tmul,
      LinearEquiv.symm_apply_apply,TensorProduct.lid_tmul,smul_eq_mul]
  refine ⟨e,h,?_⟩
  intro f hf
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro x y
  obtain ⟨x,rfl⟩ := (value_bijective A).2 x
  obtain ⟨y,rfl⟩ := (value_bijective B).2 y
  exact (hf x y).trans (h x y).symm

def tensorFiber (b : Bilinear A.source B.source T.source) (hb : IsTensor b) :
    (V[A] ⊗[k] V[B]) ≃ₗ[k] V[T] :=
  (tensor_unique_at_origin (A := A) (B := B) (T := T) b hb).exists.choose

theorem tensor_value (b : Bilinear A.source B.source T.source) (hb : IsTensor b)
    (x : Sec A.source ⊤) (y : Sec B.source ⊤) :
    tensorFiber (A := A) (B := B) (T := T) b hb (value A x ⊗ₜ[k] value B y) =
      value T (b.app ⊤ x y) :=
  (tensor_unique_at_origin (A := A) (B := B) (T := T) b hb).exists.choose_spec x y

theorem tensor_natural {A' B' T' : Bundle k}
    (b : Bilinear A.source B.source T.source) (hb : IsTensor b)
    (c : Bilinear A'.source B'.source T'.source) (hc : IsTensor c)
    (f : A ⟶ A') (g : B ⟶ B') (h : T ⟶ T')
    (comm : ∀ U x y, h.base.val.app (op U) (b.app U x y) =
      c.app U (f.base.val.app (op U) x) (g.base.val.app (op U) y))
    (x : V[A]) (y : V[B]) :
    (fiber k).map h (tensorFiber (A := A) (B := B) (T := T) b hb (x ⊗ₜ[k] y)) =
      tensorFiber (A := A') (B := B') (T := T') c hc
        ((fiber k).map f x ⊗ₜ[k] (fiber k).map g y) := by
  obtain ⟨x,rfl⟩ := (value_bijective A).2 x
  obtain ⟨y,rfl⟩ := (value_bijective B).2 y
  rw [tensor_value,value_map,value_map,value_map,tensor_value,comm]

/-- A sheaf evaluation pairing representing the tensor product with
target the unit goes to a perfect pairing over the field. -/
theorem dual_at_origin (b : Bilinear A.source B.source (𝒪 Z₀)) (hb : IsTensor b) :
    ∃! e : V[A] ≃ₗ[k] Module.Dual k V[B], ∀ x y,
      e (value A x) (value B y) = evaluate (b.app ⊤ x y) := by
  obtain ⟨v⟩ := free A
  obtain ⟨w⟩ := free B
  obtain ⟨t,ht⟩ := product_frame (A := A) (B := B) (T := trivial k) b hb v w
  let z := RigidLine.unitValue (Z := Z₀) t
  let c := Units.map (evaluate (k := k)).toMonoidHom z
  let p : k ≃ₗ[k] k := LinearEquiv.smulOfUnit (M := k) c
  let e := ((coordinate (A := A) v).symm.trans (LinearMap.ringLmapEquivSelf k k k).symm).trans
    (LinearEquiv.arrowCongr (coordinate (A := B) w) p)
  have h : ∀ x y, e (value A x) (value B y) = evaluate (b.app ⊤ x y) := by
    intro x y
    obtain ⟨r,rfl⟩ := all_sections (A := A) v x
    obtain ⟨s,rfl⟩ := all_sections (A := B) w y
    refine Eq.trans ?_ (congrArg (evaluate (k := k)) (ht r s)).symm
    rw [value_frame,value_frame]
    simp only [e,LinearEquiv.trans_apply,LinearEquiv.arrowCongr_apply,LinearEquiv.symm_apply_apply]
    change evaluate z.val * (s*r) =
      evaluate (t.hom.val.app (op ⊤) (Sections.baseScalars k (r*s)))
    have he (a : Γ(Z₀,⊤)) : t.hom.val.app (op ⊤) a = a * z.val := by
      have m := (t.hom.val.app (op ⊤)).hom.map_smul a (1 : Γ(Z₀,⊤))
      change t.hom.val.app (op ⊤) (show Γ(Z₀,⊤) from a*1) = a * z.val at m
      rwa [mul_one] at m
    rw [he,map_mul,evaluate_constant,mul_comm s r,mul_comm]
  refine ⟨e,h,?_⟩
  intro f hf
  apply LinearEquiv.ext
  intro x
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := (value_bijective A).2 x
  obtain ⟨y,rfl⟩ := (value_bijective B).2 y
  exact (hf x y).trans (h x y).symm

end

end
end GLCProjectiveGlobal.Origin
