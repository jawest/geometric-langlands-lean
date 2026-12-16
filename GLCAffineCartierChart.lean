import GLCAffineCartierPullback

/-!
# Charts with a specified presentation of their restriction

A chart carries an affine object, an overlap object and an isomorphism
from the latter to the actual restriction. A map respects this identification.
-/

open CategoryTheory
namespace GLCAffineCartier.TwoChart
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

variable {C D U V : Type*} [Category C] [Category D] [Category U] [Category V]

structure Chart (L : C ⥤ U) where
  affine : C
  overlap : U
  frame : overlap ≅ L.obj affine

variable {L : C ⥤ U} {R : D ⥤ V}

def canonicalChart (L : C ⥤ U) (X : C) : Chart L := ⟨X, L.obj X, Iso.refl _⟩

@[ext] structure ChartMap (X Y : Chart L) where
  affine : X.affine ⟶ Y.affine
  overlap : X.overlap ⟶ Y.overlap
  square : overlap ≫ Y.frame.hom = X.frame.hom ≫ L.map affine

instance chartCategory : Category (Chart L) where
  Hom := ChartMap
  id X := ⟨𝟙 _, 𝟙 _, by simp⟩
  comp f g := ⟨f.affine ≫ g.affine, f.overlap ≫ g.overlap, by
    rw [Category.assoc, g.square, ← Category.assoc, f.square, Functor.map_comp, Category.assoc]⟩
  id_comp f := ChartMap.ext (Category.id_comp _) (Category.id_comp _)
  comp_id f := ChartMap.ext (Category.comp_id _) (Category.comp_id _)
  assoc f g h := ChartMap.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

def chartIso {X Y : Chart L} (a : X.affine ≅ Y.affine) (b : X.overlap ≅ Y.overlap)
    (h : b.hom ≫ Y.frame.hom = X.frame.hom ≫ L.map a.hom) : X ≅ Y where
  hom := ⟨a.hom, b.hom, h⟩
  inv := ⟨a.inv, b.inv, by
    apply (cancel_epi b.hom).mp
    rw [← Category.assoc, b.hom_inv_id, Category.id_comp, ← Category.assoc,
      h, Category.assoc, ← L.map_comp, a.hom_inv_id, L.map_id, Category.comp_id]⟩
  hom_inv_id := ChartMap.ext a.hom_inv_id b.hom_inv_id
  inv_hom_id := ChartMap.ext a.inv_hom_id b.inv_hom_id

/-- Apply functors on each side of the restriction square. -/
def chartFunctor (F : C ⥤ D) (G : U ⥤ V) (t : L ⋙ G ≅ F ⋙ R) : Chart L ⥤ Chart R where
  obj X := ⟨F.obj X.affine, G.obj X.overlap, G.mapIso X.frame ≪≫ t.app X.affine⟩
  map {X Y} f := ⟨F.map f.affine, G.map f.overlap, by
    change G.map f.overlap ≫ G.map Y.frame.hom ≫ t.hom.app _ =
      (G.map X.frame.hom ≫ t.hom.app _) ≫ R.map (F.map f.affine)
    have e := t.hom.naturality f.affine
    simp only [Functor.comp_map] at e
    rw [← Category.assoc, ← G.map_comp, f.square, G.map_comp,
      Category.assoc, e, Category.assoc]⟩
  map_id _ := ChartMap.ext (F.map_id _) (G.map_id _)
  map_comp f g := ChartMap.ext (F.map_comp _ _) (G.map_comp _ _)

variable (e : C ≌ D) (d : U ≌ V)
  (s : L ⋙ d.functor ≅ e.functor ⋙ R) (b : e.inverse ⋙ L ≅ R ⋙ d.inverse)
  (hu : ∀ M, d.unit.app (L.obj M) ≫ d.inverse.map (s.hom.app M) =
    L.map (e.unit.app M) ≫ b.hom.app (e.functor.obj M))
  (hc : ∀ P, s.hom.app (e.inverse.obj P) ≫ R.map (e.counit.app P) =
    d.functor.map (b.hom.app P) ≫ d.counit.app (R.obj P))
local notation "F₀" => chartFunctor (CategoryTheory.Equivalence.functor e)
  (CategoryTheory.Equivalence.functor d) s
local notation "H₀" => chartFunctor (CategoryTheory.Equivalence.inverse e)
  (CategoryTheory.Equivalence.inverse d) (Iso.symm b)

include hu in
private theorem unit_frame (X : Chart L) :
    d.unit.app X.overlap ≫ ((H₀).obj ((F₀).obj X)).frame.hom =
      X.frame.hom ≫ L.map (e.unit.app X.affine) := by
  change d.unit.app X.overlap ≫
    d.inverse.map (d.functor.map X.frame.hom ≫ s.hom.app X.affine) ≫
      b.inv.app (e.functor.obj X.affine) = _
  have h := d.unit.naturality X.frame.hom
  simp only [Functor.id_map, Functor.comp_map] at h
  erw [Functor.map_comp, Category.assoc (d.inverse.map _),
    ← Category.assoc, ← h, Category.assoc, ← Category.assoc (d.unit.app _),
    hu, Category.assoc, b.hom_inv_id_app, Category.comp_id]

include hc in
private theorem counit_frame (Y : Chart R) :
    d.counit.app Y.overlap ≫ Y.frame.hom =
      ((F₀).obj ((H₀).obj Y)).frame.hom ≫ R.map (e.counit.app Y.affine) := by
  change _ = (d.functor.map (d.inverse.map Y.frame.hom ≫ b.inv.app Y.affine) ≫
    s.hom.app (e.inverse.obj Y.affine)) ≫ _
  have h := d.counit.naturality Y.frame.hom
  simp only [Functor.id_map, Functor.comp_map, Functor.id_obj, Functor.comp_obj] at h
  rw [Category.assoc, hc, Functor.map_comp, Category.assoc,
    ← Category.assoc (d.functor.map (b.inv.app _)), ← Functor.map_comp,
    b.inv_hom_id_app, d.functor.map_id, Category.id_comp]
  exact h.symm

include hu hc in
def chartEquivalence : Chart L ≌ Chart R where
  functor := F₀
  inverse := H₀
  unitIso := NatIso.ofComponents (fun X =>
    chartIso (e.unitIso.app X.affine) (d.unitIso.app X.overlap) (unit_frame e d s b hu X))
    (fun f => ChartMap.ext (e.unit.naturality f.affine) (d.unit.naturality f.overlap))
  counitIso := NatIso.ofComponents (fun Y =>
    chartIso (e.counitIso.app Y.affine) (d.counitIso.app Y.overlap) (counit_frame e d s b hc Y))
    (fun f => ChartMap.ext (e.counit.naturality f.affine) (d.counit.naturality f.overlap))
  functor_unitIso_comp X := ChartMap.ext (e.functor_unit_comp X.affine)
    (d.functor_unit_comp X.overlap)

end
end GLCAffineCartier.TwoChart
