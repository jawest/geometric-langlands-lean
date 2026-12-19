import GLCAffineCechObject
import GLCAmitsurModuleCategory
import Mathlib.CategoryTheory.InducedCategory

/-! Ordinary faithfully flat descent for affine associated sheaves. Objects
keep their module presentations. Arrows are actual scheme-module maps,
subject upstairs to the square on the two scheme projections. -/

open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCAffineOverlapScheme GLCAffineTildeFunctor
open GLCAffineCechObject GLCAffineCechRecovery GLCAffinePullbackNatural
open GLCAmitsurModuleCategory (Coact)
open GLCAffineCechHom (tilde_faithful)

namespace GLCAffineCechCategory
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 380000
set_option maxRecDepth 400

-- Keep the chosen object preimages and the specified counit. This avoids
-- replacing the invariant modules by arbitrary witnesses of essential surjectivity.
private def chosen {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) (h : F.FullyFaithful) (b : D → C) (k : ∀ X, F.obj (b X) ≅ X) :
    C ≌ D where
  functor := F
  inverse := {
    obj := b
    map := fun {X Y} f => h.preimage ((k X).hom ≫ f ≫ (k Y).inv)
    map_id := by intro X; simp
    map_comp := by
      intro X Y Z f g
      apply h.map_injective
      simp }
  unitIso := NatIso.ofComponents (fun X => (h.preimageIso (k (F.obj X))).symm) (by
    intro X Y f
    apply h.map_injective
    simp)
  counitIso := NatIso.ofComponents k (by intro X Y f; simp)
  functor_unitIso_comp := by intro X; simp

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- The category induced by tilde. Its objects are presentations by modules
and its Hom sets are the entire Hom sets of the corresponding sheaves. -/
abbrev Associated := InducedCategory _ (tildeFunctor A).obj

private def fullyTilde : (tildeFunctor A).FullyFaithful := by
  letI := tilde_faithful A
  letI : (tildeFunctor A).Full :=
    ⟨fun {X Y} f => GLCAffineCartier.Full.tilde_full X (N := Y) f⟩
  exact Functor.FullyFaithful.ofFullyFaithful _

private def underlying : Associated A ⥤ ModuleCat.{u} A where
  obj M := M
  map f := (fullyTilde A).preimage f
  map_id _ := (fullyTilde A).preimage_id
  map_comp f g := (fullyTilde A).preimage_comp f g

private def underlyingFF : (underlying A).FullyFaithful where
  preimage f := (tildeFunctor A).map f
  map_preimage f := (fullyTilde A).preimage_map f
  preimage_map f := (fullyTilde A).map_preimage f

/-- A presented associated sheaf on Spec B with geometric cocycle. -/
structure Descent where
  M : ModuleCat.{u} B
  [modA : Module A M]
  [tower : IsScalarTower A B M]
  t : Transition A B M
  law : Cocycle A B M t

attribute [instance] Descent.modA Descent.tower

instance descentCategory : Category (Descent A B) where
  Hom X Y := {f : tilde X.M ⟶ tilde Y.M // (pull (first A B)).map f ≫ Y.t.hom =
    X.t.hom ≫ (pull (second A B)).map f}
  id X := ⟨𝟙 _, by rw [(pull (first A B)).map_id, (pull (second A B)).map_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.val ≫ g.val, by
    rw [(pull (first A B)).map_comp, (pull (second A B)).map_comp, Category.assoc, g.property, ← Category.assoc,
      f.property, Category.assoc]⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

/-- Forget the cocycle and view the actual sheaf and its maps upstairs. -/
def upstairs : Descent A B ⥤ (Spec (CommRingCat.of B)).Modules where
  obj X := tilde X.M
  map f := f.val

/-- Realize a module coaction and its equivariant arrows geometrically. -/
def realize : Coact A B ⥤ Descent A B where
  obj P := {
    M := ModuleCat.of B P.carrier
    t := GLCAffineCechSheaf.cechSheafIso A B (ModuleCat.of B P.carrier) P.datum
    law := GLCAffineTripleSheaf.cocycle A B (ModuleCat.of B P.carrier) P.datum }
  map {P Q} f :=
    ⟨(tildeFunctor B).map (ModuleCat.ofHom f.hom),
      GLCAffineCechSheaf.cechSheafIso_natural A B (P := ModuleCat.of B P.carrier)
        (Q := ModuleCat.of B Q.carrier) (D := P.datum) (D' := Q.datum)
        (ModuleCat.ofHom f.hom) f.comm⟩
  map_id P := Subtype.ext ((tildeFunctor B).map_id (ModuleCat.of B P.carrier))
  map_comp f g := Subtype.ext ((tildeFunctor B).map_comp
    (ModuleCat.ofHom f.hom) (ModuleCat.ofHom g.hom))

private def realizeFF : (realize A B).FullyFaithful := by
  letI : (realize A B).Faithful := ⟨by
    intro P Q f g e
    letI := tilde_faithful B
    have h : (tildeFunctor B).map (ModuleCat.ofHom f.hom) =
        (tildeFunctor B).map (ModuleCat.ofHom g.hom) := congrArg Subtype.val e
    exact GLCAmitsurModuleCategory.Hom.ext
      (congrArg ModuleCat.Hom.hom ((tildeFunctor B).map_injective h))⟩
  letI : (realize A B).Full := ⟨by
    intro P Q u
    obtain ⟨f, ⟨hf, he⟩, _⟩ := GLCAffineCechHom.extract A B
      (P := ModuleCat.of B P.carrier) (Q := ModuleCat.of B Q.carrier)
      P.datum Q.datum u.val u.property
    exact ⟨⟨f.hom, hf⟩, Subtype.ext he⟩⟩
  exact Functor.FullyFaithful.ofFullyFaithful _

/-- The coaction attached to the supplied geometric isomorphism and triangle. -/
def read (X : Descent A B) : Coact A B where
  carrier := X.M
  datum := recover A B X.M X.t X.law

private def same (M : ModuleCat.{u} B) [Module A M] [IsScalarTower A B M]
    (s t : Transition A B M) (hs : Cocycle A B M s) (ht : Cocycle A B M t)
    (h : s = t) : (⟨M, s, hs⟩ : Descent A B) ≅ ⟨M, t, ht⟩ where
  hom := ⟨𝟙 (tilde M), by
    rw [(pull (first A B)).map_id, (pull (second A B)).map_id, Category.id_comp, Category.comp_id]
    exact congrArg Iso.hom h.symm⟩
  inv := ⟨𝟙 (tilde M), by
    rw [(pull (first A B)).map_id, (pull (second A B)).map_id, Category.id_comp, Category.comp_id]
    exact congrArg Iso.hom h⟩
  hom_inv_id := Subtype.ext (Category.id_comp (𝟙 (tilde M)))
  inv_hom_id := Subtype.ext (Category.id_comp (𝟙 (tilde M)))

private def restore (X : Descent A B) : (realize A B).obj (read A B X) ≅ X :=
  same A B X.M _ X.t (GLCAffineTripleSheaf.cocycle A B X.M (recover A B X.M X.t X.law))
    X.law (transition_recover A B X.M X.t X.law)

/-- The scalar-extension presentation of geometric pullback. -/
def forward : Associated A ⥤ Descent A B :=
  (underlying A ⋙ GLCAmitsurModuleCategory.extend A B) ⋙ realize A B

/-- A fixed presentation of the descended sheaf, given by the actual equalizer. -/
def invariant (X : Descent A B) : Associated A :=
  invariantModule A B X.M (recover A B X.M X.t X.law)

/-- The module recovery isomorphism regarded as a geometric descent isomorphism. -/
def counitAt [Module.Flat A B] (X : Descent A B) :
    (forward A B).obj (invariant A B X) ≅ X :=
  (realize A B).mapIso (GLCAmitsurModuleCategory.counitAt A B (read A B X)) ≪≫
    restore A B X

local notation "cov" => Spec.map (CommRingCat.ofHom (algebraMap A B))
local notation "baseSheaf" => inducedFunctor (tildeFunctor A).obj

/-- The underlying forward functor agrees naturally with scheme pullback,
on all sheaf maps between the presented objects. -/
def comparison : baseSheaf ⋙ pull cov ≅ forward A B ⋙ upstairs A B :=
  NatIso.ofComponents (fun M =>
    (pullToTensorNatIso (R := A) (S := B)).app ((underlying A).obj M)) (by
    intro M N f
    have h := pullToTensor_natural (S := B) ((fullyTilde A).preimage
      (X := (underlying A).obj M) (Y := (underlying A).obj N) f)
    rw [(fullyTilde A).map_preimage] at h
    exact h)

local notation "D[" X "]" => recover A B (Descent.M X) (Descent.t X) (Descent.law X)
local notation "r[" X "]" => recoverIso A B (Descent.M X) D[X]

/-- In actual pullback coordinates the chosen counit is the flat recovery map. -/
theorem counit_comparison [Module.Flat A B] (X : Descent A B) :
    (comparison A B).hom.app (invariant A B X) ≫ (upstairs A B).map (counitAt A B X).hom =
      (r[X]).hom := by
  let a := (tildeFunctor B).map (ModuleCat.ofHom
    (X := (tensorFunctor A B).obj (invariantModule A B X.M D[X])) (Y := X.M)
    (GLCAmitsurEffective.recover A B X.M D[X]).toLinearMap)
  exact congrArg (fun u => (comparison A B).hom.app (invariant A B X) ≫ u)
    (Category.comp_id a)

private theorem remove_inverse {C : Type*} [Category C] {X Y Z W : C}
    (a : X ≅ Y) (b : Y ≅ Z) (c : W ≅ Z) (d : X ≅ W)
    (h : a ≪≫ b ≪≫ c.symm = d) : a ≪≫ b = d ≪≫ c := by
  subst d
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem transport (M : ModuleCat.{u} A) :
    (pull (first A B)).mapIso ((pullToTensorNatIso (R := A) (S := B)).app M) ≪≫
      GLCAffineCechSheaf.cechSheafIso A B (GLCAffineLocalizedBaseChange.Over (S := B) M)
        (GLCAmitsurEffective.canonical A B M) =
      GLCAffineCechGeometric.geometric A B M ≪≫
        (pull (second A B)).mapIso ((pullToTensorNatIso (R := A) (S := B)).app M) := by
  apply remove_inverse
  exact GLCAffineCechGeometric.transported_eq_geometric A B M

/-- The forward transition, under the comparison, is the canonical one
through the common composite to Spec A. -/
theorem comparison_transition (M : Associated A) :
    (pull (first A B)).mapIso ((comparison A B).app M) ≪≫ ((forward A B).obj M).t =
      GLCAffineCechGeometric.geometric A B (show ModuleCat.{u} A from M) ≪≫
        (pull (second A B)).mapIso ((comparison A B).app M) := by
  have e : (comparison A B).app M =
      (pullToTensorNatIso (R := A) (S := B)).app (show ModuleCat.{u} A from M) := rfl
  have t : ((forward A B).obj M).t =
      GLCAffineCechSheaf.cechSheafIso A B
        (GLCAffineLocalizedBaseChange.Over (S := B) (show ModuleCat.{u} A from M))
        (GLCAmitsurEffective.canonical A B (show ModuleCat.{u} A from M)) := by
    simp only [forward, Functor.comp_obj, realize, GLCAmitsurModuleCategory.extend]
    rfl
  rw [e, t]
  exact transport A B M

variable [Module.FaithfullyFlat A B]

/-- Effective descent for associated modules with their presentations retained.
The inverse on objects is the invariant sheaf and the counit is multiplication. -/
def equivalence : Associated A ≌ Descent A B :=
  chosen (forward A B)
    (((underlyingFF A).comp (GLCAmitsurModuleCategory.equivalence A B).fullyFaithfulFunctor).comp
      (realizeFF A B)) (invariant A B) (counitAt A B)

private theorem conjugation {C D H : Type*} [Category C] [Category D] [Category H]
    (e : C ≌ D) (L : C ⥤ H) (R : D ⥤ H) (θ : L ≅ e.functor ⋙ R)
    {X Y : D} (f : X ⟶ Y) (a : L.obj (e.inverse.obj X) ≅ R.obj X)
    (b : L.obj (e.inverse.obj Y) ≅ R.obj Y)
    (ha : θ.hom.app (e.inverse.obj X) ≫ R.map (e.counit.app X) = a.hom)
    (hb : θ.hom.app (e.inverse.obj Y) ≫ R.map (e.counit.app Y) = b.hom) :
    a.inv ≫ L.map (e.inverse.map f) ≫ b.hom = R.map f := by
  have k := θ.hom.naturality (e.inverse.map f)
  rw [Functor.comp_map] at k
  apply (cancel_epi a.hom).mp
  rw [Iso.hom_inv_id_assoc, ← ha, ← hb, ← Category.assoc, k, Category.assoc,
    ← R.map_comp, e.counit_naturality, R.map_comp, Category.assoc]

/-- The original geometric Hom equivalence with the two presented objects bundled. -/
def mapEquiv (X Y : Descent A B) :
    (invariant A B X ⟶ invariant A B Y) ≃ (X ⟶ Y) :=
  GLCAffineCechObject.homEquiv A B X.M Y.M X.t Y.t X.law Y.law

/-- The inverse acts on actual sheaf maps by the previously checked
invariants comparison. In particular that comparison is functorial. -/
theorem inverse_map {X Y : Descent A B} (f : X ⟶ Y) :
    (equivalence A B).inverse.map f = (mapEquiv A B X Y).symm f := by
  apply (mapEquiv A B X Y).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  exact conjugation (equivalence A B) (baseSheaf ⋙ pull cov) (upstairs A B) (comparison A B)
    f (r[X]) (r[Y]) (counit_comparison A B X) (counit_comparison A B Y)

private theorem unit_square {C D H : Type*} [Category C] [Category D] [Category H]
    (e : C ≌ D) (L : C ⥤ H) (R : D ⥤ H) (θ : L ≅ e.functor ⋙ R)
    (M : C) (a : L.obj (e.inverse.obj (e.functor.obj M)) ≅ R.obj (e.functor.obj M))
    (ha : θ.hom.app (e.inverse.obj (e.functor.obj M)) ≫ R.map (e.counit.app (e.functor.obj M))
      = a.hom) :
    L.map (e.unit.app M) ≫ a.hom = θ.hom.app M := by
  have h := θ.hom.naturality (e.unit.app M)
  simp only [Functor.id_obj, Functor.comp_obj, Functor.comp_map] at h
  rw [← ha, ← Category.assoc, h, Category.assoc,
    ← R.map_comp, e.functor_unit_comp, R.map_id, Category.comp_id]

/-- On the actual scheme pullback, the unit followed by recovery is the
canonical map from pullback to the sheaf of the scalar extension. -/
theorem unit_comparison (M : Associated A) :
    (baseSheaf ⋙ pull cov).map ((equivalence A B).unit.app M) ≫
      (r[(forward A B).obj M]).hom = (comparison A B).hom.app M :=
  unit_square (equivalence A B) (baseSheaf ⋙ pull cov) (upstairs A B) (comparison A B) M
    (r[(forward A B).obj M]) (counit_comparison A B ((forward A B).obj M))

end
end GLCAffineCechCategory
