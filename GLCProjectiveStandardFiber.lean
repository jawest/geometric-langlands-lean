import GLCProjectiveStandardConnection

/-!
## Fiber of ordinary line connections at [1:0] on standard binary Proj

Take the actual scheme-module pullback along T₁/T₀ = 0 and then sections
over Spec k. The horizontal square uniquely determines the tensor map.
We use the rank-one argument directly on Proj with its relative derivation
and the comparison of the two graded shifts 0 and −2 with the glued twists.
The tensor comparison applies to any representing bilinear sheaf map.
-/

namespace GLCProjectiveGlobal.OnProj.AtOrigin
open CategoryTheory AlgebraicGeometry Opposite GLCSchemeModulePullback
open GLC1.ProjectiveLine TwoChart Equalizer Cohomology
open GLCAffineCartier.Regular
open GLCAffineCartier.Forms (Bilinear IsTensor)
open GLCSchemeModuleScalar (scalar scalar_atOne scalar_app pullUnitIso_scalar)
open Polynomial
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000
set_option maxRecDepth 1600
set_option synthInstance.maxHeartbeats 100000
set_option quotPrecheck false
variable {k : Type u} [Field k]
local notation "Z₀" => Standard.ProjLine k
local notation "K₀" => Spec (CommRingCat.of k)
local notation:max "𝒪" X:max => SheafOfModules.unit (Scheme.ringCatSheaf X)
local notation "Ω₀" => Shift.sheaf k (-2)
local notation "δ₀" => differential (k := k)
local notation "F₀" => SheafOfModules.toSheaf (Z₀).ringCatSheaf

local notation "G₀" => GLCAffineCokernel.globalSections k
local notation "V₀" => ModuleCat.of k k

section
/-- Unframed lines with a connection, allowing any representing tensor target. -/
structure Bundle (k : Type u) [Field k] where
  source : (Standard.ProjLine k).Modules
  target : (Standard.ProjLine k).Modules
  d : underlying source ⟶ underlying target
  line : Line source
  law : Connection d

/-- The commutative square is in abelian sheaves. Both vertical maps are
module maps. The form map will be uniquely determined by the source map. -/
structure Arrow (A B : Bundle k) where
  base : A.source ⟶ B.source
  form : A.target ⟶ B.target
  square : A.d ≫ (F₀).map form = (F₀).map base ≫ B.d

instance bundleCategory : Category (Bundle k) where
  Hom := Arrow
  id A := ⟨𝟙 _, 𝟙 _, by simp⟩
  comp f g := ⟨f.base ≫ g.base, f.form ≫ g.form, by
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, f.square,
      Category.assoc, g.square, Category.assoc]⟩
  id_comp f := by cases f; simp
  comp_id f := by cases f; simp
  assoc f g h := by cases f; cases g; cases h; simp

def forgetLine (k : Type u) [Field k] : Bundle k ⥤ (Standard.ProjLine k).Modules where
  obj A := A.source
  map f := f.base

open GLCAffineBundle GLCAffineTildeLocalQuotient
theorem unit_line : Line (𝒪 Z₀) := by
  intro i
  let M := ModuleCat.of k[X] k[X]
  let v : ModuleCat.tilde M ≅ (pull (Standard.inclusion k (Standard.index i))).obj (𝒪 Z₀) :=
    GLCAffineTildeUnit.frameIso (M := M) (LinearEquiv.refl _ _) ≪≫ (pullUnitIso (Standard.inclusion k (Standard.index i))).symm
  refine ⟨(local_iff M v).mpr ⟨inferInstance, inferInstance⟩, fun p => ?_⟩
  let m : Global ((pull (Standard.inclusion k (Standard.index i))).obj (𝒪 Z₀)) ≅ M :=
    (GLCAffineQCoh.affine k[X]).fullyFaithfulFunctor.preimageIso
      (InducedCategory.isoMk
        (GLCAffineFractions.presentation _ (GLCAffineFractions.of_presentation _ v) ≪≫ v.symm))
  refine (rank_congr k[X] m p).trans ?_
  unfold Module.rankAtStalk
  rw [(LocalizedModule.equivTensorProduct p.asIdeal.primeCompl M).finrank_eq,
    Module.finrank_baseChange]
  exact Module.finrank_self _

def trivial (k : Type u) [Field k] : Bundle k where
  source := 𝒪 (Standard.ProjLine k)
  target := Shift.sheaf k (-2)
  d := ordinary
  line := unit_line
  law := ordinary_connection

def transportD {M N : (Standard.ProjLine k).Modules} (f : M ⟶ N) (d : Relative M) : Relative N where
  app U := (f.val.app (op U)).hom.toAddMonoidHom.comp (d.app U)
  res := by
    intro U V i x
    change f.val.app (op V) (d.app V _) = N.val.map i.op (f.val.app (op U) _)
    rw [d.res, PresheafOfModules.naturality_apply]
  mul U x y := by
    change f.val.app (op U) (d.app U (x * y)) = _
    rw [d.mul, map_add, map_smul, map_smul]
    rfl
  constant s U hu x c h := by
    change f.val.app (op U) (d.app U x) = 0
    rw [d.constant s U hu x c h, map_zero]

theorem cancel_ordinary {N : (Standard.ProjLine k).Modules} {a b : Ω₀ ⟶ N}
    (e : ordinary ≫ (F₀).map a = ordinary ≫ (F₀).map b) : a = b := by
  let δ := transportD b δ₀
  apply (universal δ).unique
  · intro U x
    exact congrArg (fun t : underlying (𝒪 Z₀) ⟶ underlying N => t.val.app (op U) x) e
  · exact fun _ _ => rfl

end

section
/-- The k-point [1:0] in D₊(T₀), given by T₁/T₀ = 0. -/
def point (k : Type u) [Field k] : Spec (CommRingCat.of k) ⟶ Standard.ProjLine k :=
  Spec.map (CommRingCat.ofHom (evalRingHom (0 : k))) ≫ Standard.inclusion k (Standard.index (Side.zero : Side.{u}))

local notation "P₀" => point k

theorem point_base : point k ≫ Standard.structureMap k = 𝟙 _ := by
  rw [point, Category.assoc, Standard.inclusion_base, Sections.chartBase, ← Spec.map_comp,
    ← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => eval_C))

def atZero (k : Type u) [Field k] : (Standard.ProjLine k).Modules ⥤ ModuleCat.{u} k :=
  pull (point k) ⋙ GLCAffineCokernel.globalSections k

def evaluate : Γ(Z₀, ⊤) →+* k :=
  ((P₀).appTop ≫ (Scheme.ΓSpecIso (.of k)).hom).hom

def baseScalars (k : Type u) [Field k] : k →+* Γ(Standard.ProjLine k, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (Standard.structureMap k).appTop).hom

theorem evaluate_constant (r : k) : evaluate (baseScalars k r) = r := by
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ (Standard.structureMap k).appTop ≫
    (point k).appTop ≫ (Scheme.ΓSpecIso (.of k)).hom) r = r
  rw [← Category.assoc (Standard.structureMap k).appTop, ← Scheme.comp_appTop,
    point_base, Scheme.id_appTop, Category.id_comp]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of k)).inv_hom_id r

open scoped GLC1.ProjectiveLine.Sections

theorem globals_constant (x : Γ(model k, ⊤)) : ∃ r, Sections.baseScalars k r = x := by
  let e := ShiftProduct.unitIso (ShiftProduct.coords k)
  let u := e.hom.val.app (op ⊤)
  let v : Sections.Global k 0 := u (1 : Γ(model k, ⊤))
  have hv : v ≠ 0 := by
    intro h
    have he : (1 : Γ(model k, ⊤)) = 0 := (ShiftProduct.iso_bijective e ⊤).1
      (h.trans (map_zero u.hom).symm)
    let f := ((chartMap k Side.zero).appTop ≫ (Scheme.ΓSpecIso (.of k[X])).hom).hom
    have hh := congrArg f he
    rw [map_one, map_zero] at hh
    exact one_ne_zero hh
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp
    (Sections.global_finrank k 0) (u x)
  refine ⟨r, (ShiftProduct.iso_bijective e ⊤).1 ?_⟩
  rw [Sections.global_smul] at hr
  have h := u.hom.map_smul (Sections.baseScalars k r) (1 : Γ(model k, ⊤))
  change u (show Γ(model k, ⊤) from Sections.baseScalars k r * 1) = _ at h
  rw [mul_one] at h
  exact h.trans hr

theorem constant_evaluate (x : Γ(Z₀, ⊤)) : baseScalars k (evaluate x) = x := by
  let e := (Standard.comparison k).hom
  obtain ⟨r, hr⟩ := globals_constant (e.appTop x)
  have h : baseScalars k r = x := by
    apply (ConcreteCategory.bijective_of_isIso (Standard.comparison k).hom.appTop).1
    refine Eq.trans ?_ hr
    change ((Scheme.ΓSpecIso (.of k)).inv ≫ (Standard.structureMap k).appTop ≫
      (Standard.comparison k).hom.appTop) r = _
    rw [← Scheme.comp_appTop, Standard.comparison_base]
    rfl
  rw [← h, evaluate_constant]

def constants (k : Type u) [Field k] : k ≃+* Γ(Standard.ProjLine k, ⊤) :=
  RingEquiv.ofRingHom (baseScalars k) evaluate
    (RingHom.ext constant_evaluate) (RingHom.ext evaluate_constant)

def fieldSections :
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

theorem scalar_eval (r : Γ(Z₀, ⊤)) (x : k) :
    (atZero k).map (scalar r) (unitFiber.hom x) = unitFiber.hom (x * evaluate r) := by
  let e := (G₀).mapIso (pullUnitIso P₀)
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  have h : (atZero k).map (scalar r) ≫ e.hom = e.hom ≫ (G₀).map (scalar ((P₀).appTop r)) := by
    exact ((G₀).map_comp _ _).symm.trans ((congrArg (G₀).map
      (pullUnitIso_scalar P₀ r)).trans ((G₀).map_comp _ _))
  have t (z : k) : e.hom (unitFiber.hom z) = (fieldSections (k := k)).hom z :=
    ConcreteCategory.congr_hom (show unitFiber.hom ≫ e.hom = (fieldSections (k := k)).hom by
      change ((fieldSections (k := k)).hom ≫ e.inv) ≫ e.hom = _
      rw [Category.assoc, e.inv_hom_id, Category.comp_id]) z
  refine (ConcreteCategory.congr_hom h (unitFiber.hom x)).trans ?_
  change (G₀).map (scalar ((P₀).appTop r)) (e.hom (unitFiber.hom x)) = _
  rw [t, t]
  change (scalar ((P₀).appTop r)).val.app (op (⊤ : (K₀).Opens))
    ((Scheme.ΓSpecIso (.of k)).inv x) = (Scheme.ΓSpecIso (.of k)).inv (x * evaluate r)
  rw [scalar_app, map_mul]
  have he : (Scheme.ΓSpecIso (.of k)).inv (evaluate r) = (P₀).appTop r :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of k)).hom_inv_id _
  rw [he, show (homOfLE (le_top : (⊤ : (K₀).Opens) ≤ ⊤)).op = 𝟙 (op ⊤) from rfl,
    (K₀).presheaf.map_id]
  rfl

end

section
variable {Z : Scheme.{u}}
def coordEnd (Z : Scheme.{u}) : (𝒪 Z ⟶ 𝒪 Z) ≃ Γ(Z, ⊤) :=
  (SheafOfModules.unitHomEquiv (𝒪 Z)).trans (sectionsTop (𝒪 Z))

theorem coord_comp (a b : 𝒪 Z ⟶ 𝒪 Z) :
    coordEnd Z (a ≫ b) = coordEnd Z a * coordEnd Z b := by
  let r := coordEnd Z a
  change b.val.app (op ⊤) r = r * coordEnd Z b
  have h := (b.val.app (op ⊤)).hom.map_smul r (1 : Γ(Z, ⊤))
  change b.val.app (op ⊤) (show Γ(Z, ⊤) from r * 1) = _ at h
  rw [mul_one] at h
  exact h
end

section
local notation "E₀" => atZero k

theorem unit_bijective :
    Function.Bijective (fun f : 𝒪 Z₀ ⟶ 𝒪 Z₀ => (E₀).map f) := by
  let t := coordEnd Z₀
  let e : V₀ ≅ (E₀).obj (𝒪 Z₀) := unitFiber
  have scale (f : 𝒪 Z₀ ⟶ 𝒪 Z₀) (x : k) :
      (E₀).map f (e.hom x) = e.hom (x * evaluate (t f)) := by
    have eq : scalar (t f) = f := t.symm_apply_apply f
    exact (congrArg (fun g => (E₀).map g (e.hom x)) eq).symm.trans (scalar_eval _ _)
  constructor
  · intro f g h
    have eq := (scale f 1).symm.trans ((congrArg (fun m : (E₀).obj (𝒪 Z₀) ⟶
      (E₀).obj (𝒪 Z₀) => m (e.hom 1)) h).trans (scale g 1))
    rw [one_mul, one_mul] at eq
    have ht : evaluate (t f) = evaluate (t g) :=
      (ConcreteCategory.bijective_of_isIso e.hom).1 eq
    apply t.injective
    exact (constant_evaluate _).symm.trans ((congrArg (baseScalars k) ht).trans
      (constant_evaluate _))
  · intro g
    let r : k := e.inv (g (e.hom 1))
    refine ⟨scalar (baseScalars k r), ?_⟩
    apply ConcreteCategory.hom_ext
    intro y
    obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 y
    refine (scalar_eval _ x).trans ?_
    rw [evaluate_constant]
    have hr : e.hom r = g (e.hom 1) := ConcreteCategory.congr_hom e.inv_hom_id _
    have hx : e.hom x = (x : k) • e.hom 1 := by
      rw [← map_smul]
      exact congrArg e.hom (mul_one (x : k)).symm
    change e.hom ((x : k) • (show V₀ from r)) = g (e.hom x)
    rw [map_smul, hr, hx, map_smul]

/-- No choice of a basis enters the pullback functor. Isomorphisms to
the structure sheaf are used only in the proof of bijectivity. -/
theorem free_bijective {M N : (Standard.ProjLine k).Modules}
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
variable [CharZero k]

theorem free (A : Bundle k) : Nonempty (𝒪 Z₀ ≅ A.source) := by
  obtain ⟨v, _⟩ := horizontal A.line A.law
  exact ⟨v⟩

theorem no_forms (A : Bundle k) (x : Sec A.target ⊤) : x = 0 := by
  obtain ⟨_, f, _⟩ := horizontal A.line A.law
  have h : f.hom.val.app (op ⊤) x = 0 := by
    apply (ShiftProduct.iso_bijective (Shift.direct k (-2)).symm ⊤).1
    rw [map_zero]
    exact Sections.global_negative k (by decide : (-2 : ℤ) < 0) _
  rw [← iso_cancel f ⊤ x, h, map_zero]

theorem horizontal_section (A : Bundle k) (x : Sec A.source ⊤)
    (U : (Z₀).Opens) :
    A.d.val.app (op U) (A.source.val.map (homOfLE (le_top : U ≤ ⊤)).op x) = 0 := by
  let i := homOfLE (le_top : U ≤ ⊤)
  refine (ConcreteCategory.congr_hom (A.d.val.naturality i.op) x).trans ?_
  change A.target.val.map i.op (A.d.val.app (op ⊤) x) = _
  rw [no_forms A (A.d.val.app (op ⊤) x), map_zero]

variable {A B : Bundle k}

theorem form_unique (f : A.source ⟶ B.source) {g h : A.target ⟶ B.target}
    (hg : A.d ≫ (F₀).map g = (F₀).map f ≫ B.d)
    (hh : A.d ≫ (F₀).map h = (F₀).map f ≫ B.d) : g = h := by
  obtain ⟨v, t, ht⟩ := horizontal A.line A.law
  apply (cancel_epi t.inv).mp
  apply cancel_ordinary
  rw [← ht, Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp_assoc,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp, ← Functor.map_comp_assoc,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp, hg, hh]

theorem arrow_ext {f g : A ⟶ B} (e : f.base = g.base) : f = g := by
  have h := f.square
  rw [e] at h
  have t := form_unique (A := A) (B := B) g.base h g.square
  cases f
  cases g
  congr

theorem tensor_lift (f : A.source ⟶ B.source)
    (a : Bilinear Ω₀ A.source A.target) (b : Bilinear Ω₀ B.source B.target)
    (ha : IsTensor a)
    (la : ∀ U (r : Γ(Z₀, U)) (x : Sec A.source U), A.d.val.app (op U) (r • x) =
      a.app U ((δ₀).app U r) x + r • (show Sec A.target U from A.d.val.app (op U) x))
    (lb : ∀ U (r : Γ(Z₀, U)) (x : Sec B.source U), B.d.val.app (op U) (r • x) =
      b.app U ((δ₀).app U r) x + r • (show Sec B.target U from B.d.val.app (op U) x)) :
    ∃ g : A.target ⟶ B.target, (A.d ≫ (F₀).map g = (F₀).map f ≫ B.d) ∧
      ∀ U w x, g.val.app (op U) (a.app U w x) = b.app U w (f.val.app (op U) x) := by
  obtain ⟨g, hg, _⟩ := ha B.target (GLCAffineCartier.Signed.onSecond b f)
  have pair : ∀ U w x, g.val.app (op U) (a.app U w x) =
      b.app U w (f.val.app (op U) x) := hg
  refine ⟨g, ?_, pair⟩
  obtain ⟨e⟩ := free A
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  let i := homOfLE (le_top : U.unop ≤ ⊤)
  let t := e.hom.val.app (op ⊤) (1 : Γ(Z₀, ⊤))
  let y : Sec A.source U.unop := A.source.val.map i.op t
  have hy : y = e.hom.val.app U (1 : Γ(Z₀, U.unop)) := by
    unfold y t
    rw [← PresheafOfModules.naturality_apply]
    exact congrArg (e.hom.val.app U) (map_one ((Z₀).presheaf.map i.op).hom)
  let r : Γ(Z₀, U.unop) := e.inv.val.app U x
  have h : r • y = x := by
    rw [hy]
    refine ((e.hom.val.app U).hom.map_smul r (1 : Γ(Z₀, U.unop))).symm.trans ?_
    change e.hom.val.app U (show Γ(Z₀, U.unop) from r * 1) = x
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
variable [CharZero k] {A B : Bundle k}

/-- Every map of the underlying lines lifts uniquely to a horizontal
square, and its map on forms is forced by tensoring. -/
theorem complete (f : A.source ⟶ B.source) : ∃! u : A ⟶ B, u.base = f := by
  obtain ⟨a, ha, la⟩ := A.law
  obtain ⟨b, _, lb⟩ := B.law
  obtain ⟨g, hg, _⟩ := tensor_lift (A := A) (B := B) f a b ha la lb
  exact ⟨⟨f, g, hg⟩, rfl, fun _ h => arrow_ext h⟩

theorem tensor_map (u : A ⟶ B)
    (a : Bilinear Ω₀ A.source A.target) (b : Bilinear Ω₀ B.source B.target)
    (ha : IsTensor a)
    (la : ∀ U (r : Γ(Z₀, U)) (x : Sec A.source U), A.d.val.app (op U) (r • x) =
      a.app U ((δ₀).app U r) x + r • (show Sec A.target U from A.d.val.app (op U) x))
    (lb : ∀ U (r : Γ(Z₀, U)) (x : Sec B.source U), B.d.val.app (op U) (r • x) =
      b.app U ((δ₀).app U r) x + r • (show Sec B.target U from B.d.val.app (op U) x))
    (U : (Z₀).Opens) (w : Sec Ω₀ U) (x : Sec A.source U) :
    u.form.val.app (op U) (a.app U w x) = b.app U w (u.base.val.app (op U) x) := by
  obtain ⟨g, hg, pair⟩ := tensor_lift (A := A) (B := B) u.base a b ha la lb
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
variable {A B : Bundle k}
def globalHom (M : (Standard.ProjLine k).Modules) : (𝒪 Z₀ ⟶ M) ≃ Sec M ⊤ :=
  (SheafOfModules.unitHomEquiv M).trans (sectionsTop M)

/-- Evaluation of a global section by pulling back its map from the unit. -/
def value (A : Bundle k) (s : Sec A.source ⊤) : (fiber k).obj A :=
  (atZero k).map ((globalHom A.source).symm s) (unitFiber.hom 1)

def coordinate (v : 𝒪 Z₀ ≅ A.source) : k ≃ₗ[k] (fiber k).obj A :=
  (unitFiber ≪≫ (atZero k).mapIso v).toLinearEquiv

def sectionOf (v : 𝒪 Z₀ ≅ A.source) (r : k) : Sec A.source ⊤ :=
  v.hom.val.app (op ⊤) (baseScalars k r)

theorem all_sections (v : 𝒪 Z₀ ≅ A.source) (s : Sec A.source ⊤) :
    ∃ r : k, sectionOf (A := A) v r = s := by
  refine ⟨evaluate (v.inv.val.app (op ⊤) s), ?_⟩
  unfold sectionOf
  rw [constant_evaluate]
  exact iso_cancel v.symm ⊤ s

theorem value_frame (v : 𝒪 Z₀ ≅ A.source) (r : k) :
    value A (sectionOf (A := A) v r) = coordinate (A := A) v r := by
  let t := baseScalars k r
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
    obtain ⟨r, rfl⟩ := all_sections (A := A) v x
    obtain ⟨s, rfl⟩ := all_sections (A := A) v y
    rw [value_frame, value_frame] at h
    exact congrArg _ ((coordinate (A := A) v).injective h)
  · intro x
    obtain ⟨r, rfl⟩ := (coordinate (A := A) v).surjective x
    exact ⟨_, value_frame (A := A) v r⟩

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

def mulPair : Bilinear (𝒪 Z₀) (𝒪 Z₀) (𝒪 Z₀) where
  app U := LinearMap.mul Γ(Z₀, U) Γ(Z₀, U)
  res {U _} i x y := map_mul ((Z₀).presheaf.map i.op).hom (show Γ(Z₀, U) from x) (show Γ(Z₀, U) from y)

/-- Tensor products of two global frames give global frames. We use a
retraction from the tensor universal property and commutativity of
endomorphisms of the structure module. -/
theorem product_frame (b : Bilinear A.source B.source T.source) (hb : IsTensor b)
    (v : 𝒪 Z₀ ≅ A.source) (w : 𝒪 Z₀ ≅ B.source) :
    ∃ t : 𝒪 Z₀ ≅ T.source, ∀ r s : k,
      b.app ⊤ (sectionOf (A := A) v r) (sectionOf (A := B) w s) =
        sectionOf (A := T) t (r*s) := by
  let a := precompose v.inv (onSecond (mulPair (k := k)) w.inv)
  obtain ⟨g, hg, _⟩ := hb (𝒪 Z₀) a
  have eq (r s : k) :
      g.val.app (op ⊤) (b.app ⊤ (sectionOf (A := A) v r) (sectionOf (A := B) w s)) =
        baseScalars k (r*s) := by
    rw [hg, map_mul]
    exact congrArg₂ (fun x y : Γ(Z₀, ⊤) => x*y)
      (iso_cancel v ⊤ (baseScalars k r)) (iso_cancel w ⊤ (baseScalars k s))
  let x := b.app ⊤ (sectionOf (A := A) v 1) (sectionOf (A := B) w 1)
  let f := (globalHom T.source).symm x
  have hfg : f ≫ g = 𝟙 _ := by
    apply (coordEnd Z₀).injective
    change g.val.app (op ⊤) (globalHom T.source f) = (1 : Γ(Z₀, ⊤))
    unfold f
    rw [Equiv.apply_symm_apply]
    exact (eq 1 1).trans (by rw [one_mul, map_one])
  have hgf : g ≫ f = 𝟙 _ := by
    obtain ⟨u⟩ := free T
    have h : (u.hom ≫ g) ≫ (f ≫ u.inv) = (f ≫ u.inv) ≫ (u.hom ≫ g) := by
      apply (coordEnd Z₀).injective
      rw [coord_comp, coord_comp (f ≫ u.inv) (u.hom ≫ g), mul_comm]
    apply (cancel_epi u.hom).mp
    apply (cancel_mono u.inv).mp
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, hfg, Category.comp_id, Category.id_comp,
      Iso.hom_inv_id] using h
  refine ⟨⟨f, g, hfg, hgf⟩, fun r s => ?_⟩
  have h := iso_cancel (show T.source ≅ 𝒪 Z₀ from ⟨g, f, hgf, hfg⟩) ⊤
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
  obtain ⟨t, ht⟩ := product_frame (A := A) (B := B) (T := T) b hb v w
  let e := ((TensorProduct.congr (coordinate (A := A) v).symm
    (coordinate (A := B) w).symm).trans (TensorProduct.lid k k)).trans (coordinate (A := T) t)
  have h : ∀ x y, e (value A x ⊗ₜ[k] value B y) = value T (b.app ⊤ x y) := by
    intro x y
    obtain ⟨r, rfl⟩ := all_sections (A := A) v x
    obtain ⟨s, rfl⟩ := all_sections (A := B) w y
    rw [ht, value_frame, value_frame, value_frame]
    simp only [e, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      LinearEquiv.symm_apply_apply, TensorProduct.lid_tmul, smul_eq_mul]
  refine ⟨e, h, ?_⟩
  intro f hf
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro x y
  obtain ⟨x, rfl⟩ := (value_bijective A).2 x
  obtain ⟨y, rfl⟩ := (value_bijective B).2 y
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
  obtain ⟨x, rfl⟩ := (value_bijective A).2 x
  obtain ⟨y, rfl⟩ := (value_bijective B).2 y
  rw [tensor_value, value_map, value_map, value_map, tensor_value, comm]

end

section
open GLCAffineCartier.Signed (precompose onSecond tensor_iso)
open GLCAffineCartier.Recovery (tensor_second)

theorem mul_tensor : IsTensor (mulPair (k := k)) := by
  apply GLCAffineCartier.Forms.tensor_of_frames (ShiftProduct.patches (ShiftProduct.standard k))
  rintro U _
  have h : Function.Bijective (fun r : Γ(Z₀, U) => r • (1 : Γ(Z₀, U))) := by
    simpa only [smul_eq_mul, mul_one] using (Function.bijective_id (α := Γ(Z₀, U)))
  refine ⟨(1 : Γ(Z₀, U)), h, ?_⟩
  change Function.Bijective (fun r : Γ(Z₀, U) => 1 * r)
  simpa only [one_mul] using (Function.bijective_id (α := Γ(Z₀, U)))

variable [CharZero k]

/-- The tensor of any two lines is represented by the ordinary line in horizontal
coordinates. Both terms in its connection formula use the actual sheaf operators. -/
theorem product (A B : Bundle k) :
    ∃ (f : A ⟶ trivial k) (g : B ⟶ trivial k) (b : Bilinear A.source B.source (𝒪 Z₀)),
      IsIso f.base ∧ IsIso g.base ∧ IsTensor b ∧
      ∀ U x y, b.app U x y = (show Γ(Z₀, U) from f.base.val.app (op U) x) * (show Γ(Z₀, U) from g.base.val.app (op U) y) ∧
        differential.app U (b.app U x y) =
          (show Γ(Z₀, U) from g.base.val.app (op U) y) •
            (show Sec Ω₀ U from f.form.val.app (op U) (A.d.val.app (op U) x)) +
          (show Γ(Z₀, U) from f.base.val.app (op U) x) •
            (show Sec Ω₀ U from g.form.val.app (op U) (B.d.val.app (op U) y)) := by
  obtain ⟨v⟩ := free A
  obtain ⟨w⟩ := free B
  obtain ⟨f, hf⟩ := (complete (A := A) (B := trivial k) v.inv).exists
  obtain ⟨g, hg⟩ := (complete (A := B) (B := trivial k) w.inv).exists
  refine ⟨f, g, precompose v.inv (onSecond mulPair w.inv), hf.symm ▸ inferInstanceAs (IsIso v.inv),
    hg.symm ▸ inferInstanceAs (IsIso w.inv), GLCAffineCartier.Signed.tensor_iso v.symm _ (tensor_second w.symm _ mul_tensor), ?_⟩
  intro U x y
  have h {L : Bundle k} (u : L ⟶ trivial k) (t : Sec L.source U) :
      u.form.val.app (op U) (L.d.val.app (op U) t) =
        differential.app U (u.base.val.app (op U) t) :=
    congrArg (fun a : underlying L.source ⟶ underlying Ω₀ => a.val.app (op U) t) u.square
  rw [h f x, h g y, hf, hg]
  exact ⟨rfl, differential.mul U _ _⟩

def scale (a : k) : trivial k ⟶ trivial k :=
  (complete (A := trivial k) (B := trivial k) (scalar (baseScalars k a))).exists.choose

theorem scale_apply (a x : k) :
    (fiber k).map (scale a) (unitFiber.hom x) = unitFiber.hom (x*a) := by
  change (atZero k).map (scale a).base _ = _
  rw [(show (scale a).base = scalar (baseScalars k a) from
    (complete (A := trivial k) (B := trivial k) (scalar (baseScalars k a))).exists.choose_spec)]
  exact (scalar_eval (baseScalars k a) x).trans (by rw [evaluate_constant])

end

end
end GLCProjectiveGlobal.OnProj.AtOrigin
