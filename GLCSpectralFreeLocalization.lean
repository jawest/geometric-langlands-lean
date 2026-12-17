import GLCSpectralFree

/-!
# Derived evaluation at 1

The functor H⁰ inverts quasi-isomorphisms. Evaluate a localized arrow
on the class of the unit by the lifted functor. Strict representatives
and the signed homotopy criterion prove bijectivity.
-/

open CategoryTheory DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
variable {k : Type u} [Field k] {X Y Z : DG k}

def hzeroFunctor (K : Type u) [Field K] : DG K ⥤ Type u where
  obj A := Hzero A
  map f := hzeroMap f
  map_id A := by
    funext x
    obtain ⟨a,rfl⟩ := (Submodule.Quotient.mk_surjective (b0 A)) x
    rfl
  map_comp {A B C} f g := by
    funext x
    obtain ⟨a,rfl⟩ := (Submodule.Quotient.mk_surjective (b0 A)) x
    rfl

theorem hzero_inverts (K : Type u) [Field K] : (qis K).IsInvertedBy (hzeroFunctor K) := by
  intro A B w hw
  apply (isIso_iff_bijective _).mpr
  change Function.Bijective (hzeroMap w)
  constructor
  · intro x y h
    obtain ⟨a,rfl⟩ := (Submodule.Quotient.mk_surjective (b0 A)) x
    obtain ⟨b,rfl⟩ := (Submodule.Quotient.mk_surjective (b0 A)) y
    change (Submodule.Quotient.mk (cycleMap w a) : Hzero B) =
      Submodule.Quotient.mk (cycleMap w b) at h
    obtain ⟨t,ht,he⟩ := (Submodule.Quotient.eq (b0 B)).mp h
    apply (Submodule.Quotient.eq (b0 A)).mpr
    exact hw.2 0 _ (a-b).property.1 (a-b).property.2
      ⟨t,ht, by change B.M.diff t = w.val (a.val - b.val); rw [map_sub]; exact he⟩
  · intro y
    obtain ⟨b,rfl⟩ := (Submodule.Quotient.mk_surjective (b0 B)) y
    obtain ⟨x,hx,hd,t,ht,he⟩ := hw.1 0 _ b.property.1 b.property.2
    let a : z0 A := ⟨x,hx,hd⟩
    exact ⟨Submodule.Quotient.mk a, ((Submodule.Quotient.eq (b0 B)).mpr
      (show b - cycleMap w a ∈ b0 B from ⟨t,ht,eq_sub_iff_add_eq.mpr he⟩)).symm⟩

def unitClass (K : Type u) [Field K] : Hzero (regular K) :=
  Submodule.Quotient.mk (evalOne (𝟙 (regular K)))

universe v w
variable {D : Type v} [Category.{w} D] (L : DG k ⥤ D) [L.IsLocalization (qis k)]

def evalLocalized (φ : L.obj (regular k) ⟶ L.obj X) : Hzero X :=
  let F := Localization.lift (hzeroFunctor k) (hzero_inverts k) L
  let e := Localization.fac (hzeroFunctor k) (hzero_inverts k) L
  (e.inv.app (regular k) ≫ F.map φ ≫ e.hom.app X) (unitClass k)

theorem eval_map (f : regular k ⟶ X) :
    evalLocalized L (L.map f) = Submodule.Quotient.mk (evalOne f) := by
  let e := Localization.fac (hzeroFunctor k) (hzero_inverts k) L
  change (e.inv.app (regular k) ≫ (L ⋙ _).map f ≫ e.hom.app X) (unitClass k) = _
  rw [e.hom.naturality, ← Category.assoc, e.inv_hom_id_app, Category.id_comp]
  rfl

/-- The identification is natural even along localized arrows. -/
theorem eval_comp (φ : L.obj (regular k) ⟶ L.obj X) (ψ : L.obj X ⟶ L.obj Y) :
    evalLocalized L (φ ≫ ψ) =
      let F := Localization.lift (hzeroFunctor k) (hzero_inverts k) L
      let e := Localization.fac (hzeroFunctor k) (hzero_inverts k) L
      (e.inv.app X ≫ F.map ψ ≫ e.hom.app Y) (evalLocalized L φ) := by
  let F := Localization.lift (hzeroFunctor k) (hzero_inverts k) L
  let e := Localization.fac (hzeroFunctor k) (hzero_inverts k) L
  change (e.inv.app (regular k) ≫ F.map (φ ≫ ψ) ≫ e.hom.app Y) (unitClass k) =
    ((e.inv.app (regular k) ≫ F.map φ ≫ e.hom.app X) ≫
      e.inv.app X ≫ F.map ψ ≫ e.hom.app Y) (unitClass k)
  rw [F.map_comp, Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc (e.hom.app X), e.hom_inv_id_app, Category.id_comp]

theorem eval_naturality (φ : L.obj (regular k) ⟶ L.obj X) (g : X ⟶ Y) :
    evalLocalized L (φ ≫ L.map g) = hzeroMap g (evalLocalized L φ) := by
  obtain ⟨f,rfl⟩ := strict_rep L (regular_lifts k) φ
  rw [← L.map_comp, eval_map, eval_map]
  rfl

def freeEquiv (A : DG k) : (L.obj (regular k) ⟶ L.obj A) ≃ Hzero A :=
  Equiv.ofBijective (evalLocalized L) (by
    constructor
    · intro φ ψ e
      obtain ⟨f,rfl⟩ := strict_rep L (regular_lifts k) φ
      obtain ⟨g,rfl⟩ := strict_rep L (regular_lifts k) ψ
      rw [eval_map, eval_map] at e
      exact map_ht L f g ((regular_ht f g).mpr ((Submodule.Quotient.eq (b0 A)).mp e))
    · intro x
      obtain ⟨z,rfl⟩ := (Submodule.Quotient.mk_surjective (b0 A)) x
      exact ⟨L.map (freeMap z), by rw [eval_map, freeMap_one]⟩)

theorem freeEquiv_map (f : regular k ⟶ X) :
    freeEquiv L X (L.map f) = Submodule.Quotient.mk (evalOne f) := eval_map L f

end
end GLCSpectral
