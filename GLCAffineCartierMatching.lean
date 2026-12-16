import GLCAffineCartierChart

/-!
# Pairs of charts with inverse transitions

The type of allowed transitions is specified separately, since inversion
is semilinear. Morphisms on the two charts commute with the transition.
-/

open CategoryTheory
namespace GLCAffineCartier.TwoChart
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

variable {C D : Type*} [Category C] [Category D]

structure Transitions (C : Type*) [Category C] where
  sections : C ⥤ Type u
  arrow : C → C → Type u
  run : ∀ {X Y}, arrow X Y → sections.obj X → sections.obj Y

structure Matching (T : Transitions C) where
  zero : C
  infinity : C
  forward : T.arrow zero infinity
  backward : T.arrow infinity zero
  left : Function.LeftInverse (T.run backward) (T.run forward)
  right : Function.LeftInverse (T.run forward) (T.run backward)

variable {T : Transitions C} {S : Transitions D}

@[ext] structure MatchingMap (X Y : Matching T) where
  zero : X.zero ⟶ Y.zero
  infinity : X.infinity ⟶ Y.infinity
  square : ∀ x, T.sections.map infinity (T.run X.forward x) =
    T.run Y.forward (T.sections.map zero x)

theorem backward_square {X Y : Matching T} (f : MatchingMap X Y) (y : T.sections.obj X.infinity) :
    T.sections.map f.zero (T.run X.backward y) =
      T.run Y.backward (T.sections.map f.infinity y) := by
  rw [← Y.left (T.sections.map f.zero _), ← f.square, X.right y]

instance matchingCategory : Category (Matching T) where
  Hom := MatchingMap
  id X := ⟨𝟙 _, 𝟙 _, fun x => by rw [T.sections.map_id, T.sections.map_id]; rfl⟩
  comp f g := ⟨f.zero ≫ g.zero, f.infinity ≫ g.infinity, fun x => by
    rw [Functor.map_comp, Functor.map_comp, types_comp_apply, types_comp_apply, f.square,
      g.square]⟩
  id_comp f := MatchingMap.ext (Category.id_comp _) (Category.id_comp _)
  comp_id f := MatchingMap.ext (Category.comp_id _) (Category.comp_id _)
  assoc f g h := MatchingMap.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- Chosen presentations add no freedom to a morphism on the overlap. -/
theorem affine_ext {L : C ⥤ D} {X Y : Chart L} {f g : X ⟶ Y}
    (h : f.affine = g.affine) : f = g := by
  apply ChartMap.ext h
  apply (cancel_mono Y.frame.hom).mp
  rw [f.square, g.square, h]

theorem matching_ext {L : C ⥤ D} {A : Transitions (Chart L)} {X Y : Matching A}
    {f g : X ⟶ Y} (hz : f.zero.affine = g.zero.affine)
    (hi : f.infinity.affine = g.infinity.affine) : f = g :=
  MatchingMap.ext (affine_ext hz) (affine_ext hi)

def matchingIso {X Y : Matching T} (a : X.zero ≅ Y.zero) (b : X.infinity ≅ Y.infinity)
    (h : ∀ x, T.sections.map b.hom (T.run X.forward x) =
      T.run Y.forward (T.sections.map a.hom x)) : X ≅ Y where
  hom := ⟨a.hom, b.hom, h⟩
  inv := ⟨a.inv, b.inv, fun x => by
    have e := h (T.sections.map a.inv x)
    rw [← types_comp_apply (T.sections.map a.inv) (T.sections.map a.hom), ← Functor.map_comp, a.inv_hom_id, T.sections.map_id,
      types_id_apply] at e
    rw [← e, ← types_comp_apply (T.sections.map b.hom) (T.sections.map b.inv), ← Functor.map_comp, b.hom_inv_id, T.sections.map_id]
    rfl⟩
  hom_inv_id := MatchingMap.ext a.hom_inv_id b.hom_inv_id
  inv_hom_id := MatchingMap.ext a.inv_hom_id b.inv_hom_id

structure Transport (T : Transitions C) (S : Transitions D) (F : C ⥤ D) where
  send : ∀ {X Y}, T.arrow X Y → S.arrow (F.obj X) (F.obj Y)
  inverse : ∀ {X Y} (a : T.arrow X Y) (b : T.arrow Y X),
    Function.LeftInverse (T.run b) (T.run a) →
    Function.LeftInverse (S.run (send b)) (S.run (send a))
  square : ∀ {X Y : Matching T} (f : MatchingMap X Y) (x : S.sections.obj (F.obj X.zero)),
    S.sections.map (F.map f.infinity) (S.run (send X.forward) x) =
      S.run (send Y.forward) (S.sections.map (F.map f.zero) x)

def pairFunctor {F : C ⥤ D} (A : Transport T S F) : Matching T ⥤ Matching S where
  obj X := ⟨F.obj X.zero, F.obj X.infinity, A.send X.forward, A.send X.backward,
    A.inverse _ _ X.left, A.inverse _ _ X.right⟩
  map f := ⟨F.map f.zero, F.map f.infinity, A.square f⟩
  map_id _ := MatchingMap.ext (F.map_id _) (F.map_id _)
  map_comp _ _ := MatchingMap.ext (F.map_comp _ _) (F.map_comp _ _)

def pairEquivalence (e : C ≌ D) (A : Transport T S e.functor) (B : Transport S T e.inverse)
    (unit : ∀ (X : Matching T) x, T.sections.map (e.unit.app X.infinity) (T.run X.forward x) =
      T.run (B.send (A.send X.forward)) (T.sections.map (e.unit.app X.zero) x))
    (counit : ∀ (Y : Matching S) y, S.sections.map (e.counit.app Y.infinity)
      (S.run (A.send (B.send Y.forward)) y) =
      S.run Y.forward (S.sections.map (e.counit.app Y.zero) y)) :
    Matching T ≌ Matching S where
  functor := pairFunctor A
  inverse := pairFunctor B
  unitIso := NatIso.ofComponents (fun X =>
    matchingIso (e.unitIso.app X.zero) (e.unitIso.app X.infinity) (unit X))
    (fun f => MatchingMap.ext (e.unit.naturality f.zero) (e.unit.naturality f.infinity))
  counitIso := NatIso.ofComponents (fun Y =>
    matchingIso (e.counitIso.app Y.zero) (e.counitIso.app Y.infinity) (counit Y))
    (fun f => MatchingMap.ext (e.counit.naturality f.zero) (e.counit.naturality f.infinity))
  functor_unitIso_comp X := MatchingMap.ext (e.functor_unit_comp X.zero)
    (e.functor_unit_comp X.infinity)

end
end GLCAffineCartier.TwoChart
