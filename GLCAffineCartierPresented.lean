import Mathlib.CategoryTheory.Equivalence

/-!
# Keeping the presentations of realized objects

An arrow is a morphism in the target category admitting a lift to the
chosen presentations. A faithful realization determines that lift
uniquely. Thus a change to realized arrows preserves the two round trips
of an equivalence, with their original components.
-/

open CategoryTheory
namespace GLCAffineCartier.Signed
noncomputable section
universe u v w u' v' w'
set_option autoImplicit false
set_option warningAsError true

variable {C : Type u} {D : Type v} {A : Type w}
  [Category.{u'} C] [Category.{v'} D] [Category.{w'} A]

structure Presented (F : C ⥤ A) where
  charts : C

variable (F : C ⥤ A) (G : D ⥤ A)

instance presentedCategory : Category (Presented F) where
  Hom X Y := { f : F.obj X.charts ⟶ F.obj Y.charts // ∃ g, F.map g = f }
  id X := ⟨𝟙 _, 𝟙 _, F.map_id _⟩
  comp f g := ⟨f.val ≫ g.val, by
    obtain ⟨a, ha⟩ := f.property
    obtain ⟨b, hb⟩ := g.property
    exact ⟨a ≫ b, by rw [F.map_comp, ha, hb]⟩⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

def underlying : Presented F ⥤ A where
  obj X := F.obj X.charts
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

def present : C ⥤ Presented F where
  obj X := ⟨X⟩
  map f := ⟨F.map f, f, rfl⟩
  map_id _ := Subtype.ext (F.map_id _)
  map_comp _ _ := Subtype.ext (F.map_comp _ _)

theorem present_iff {X Y : C} (f : F.obj X ⟶ F.obj Y) :
    (∃ a : (present F).obj X ⟶ (present F).obj Y, a.val = f) ↔ ∃ g, F.map g = f := by
  constructor
  · rintro ⟨a, rfl⟩
    exact a.property
  · rintro ⟨a, rfl⟩
    exact ⟨(present F).map a, rfl⟩

variable [F.Faithful] [G.Faithful]

def recover : Presented F ⥤ C where
  obj X := X.charts
  map f := f.property.choose
  map_id X := by
    let f : X ⟶ X := 𝟙 X
    exact F.map_injective (f.property.choose_spec.trans (F.map_id _).symm)
  map_comp f g := by
    apply F.map_injective
    rw [F.map_comp, f.property.choose_spec, g.property.choose_spec]
    exact (f ≫ g).property.choose_spec

theorem recover_present {X Y : C} (f : X ⟶ Y) :
    (recover F).map ((present F).map f) = f :=
  F.map_injective ((present F).map f).property.choose_spec

theorem present_recover {X Y : Presented F} (f : X ⟶ Y) :
    (present F).map ((recover F).map f) = f :=
  Subtype.ext f.property.choose_spec

variable (e : C ≌ D)
local notation "L" => recover F ⋙ e.functor ⋙ present G
local notation "R" => recover G ⋙ e.inverse ⋙ present F

def presentedUnit : 𝟭 (Presented F) ≅ (L) ⋙ (R) :=
  NatIso.ofComponents (fun X => (present F).mapIso (e.unitIso.app X.charts)) (by
    intro X Y f
    change f ≫ (present F).map (e.unit.app Y.charts) =
      (present F).map (e.unit.app X.charts) ≫
      (present F).map (e.inverse.map ((recover G).map
        ((present G).map (e.functor.map ((recover F).map f)))))
    rw [recover_present]
    have h := congrArg (present F).map (e.unit.naturality ((recover F).map f))
    simp only [Functor.id_map, Functor.comp_map, Functor.map_comp, present_recover] at h
    exact h)

def presentedCounit : (R) ⋙ (L) ≅ 𝟭 (Presented G) :=
  NatIso.ofComponents (fun Y => (present G).mapIso (e.counitIso.app Y.charts)) (by
    intro X Y f
    change (present G).map (e.functor.map ((recover F).map
        ((present F).map (e.inverse.map ((recover G).map f))))) ≫
      (present G).map (e.counit.app Y.charts) =
      (present G).map (e.counit.app X.charts) ≫ f
    rw [recover_present]
    have h := congrArg (present G).map (e.counit.naturality ((recover G).map f))
    simp only [Functor.id_map, Functor.comp_map, Functor.map_comp, present_recover] at h
    exact h)

def onPresented : Presented F ≌ Presented G where
  functor := L
  inverse := R
  unitIso := presentedUnit F G e
  counitIso := presentedCounit F G e
  functor_unitIso_comp X := by
    change (present G).map (e.functor.map ((recover F).map
        ((present F).map (e.unit.app X.charts)))) ≫
      (present G).map (e.counit.app (e.functor.obj X.charts)) = _
    rw [recover_present, ← Functor.map_comp, e.functor_unit_comp]
    exact (present G).map_id _


/-- Both directions of the unit after forgetting to the target category. -/
def UnitComparison (η : F ≅ (e.functor ⋙ e.inverse) ⋙ F) : Prop :=
  ∀ X : C,
    ((onPresented F G e).unitIso.hom.app ((present F).obj X)).val = η.hom.app X ∧
    ((onPresented F G e).unitIso.inv.app ((present F).obj X)).val = η.inv.app X

theorem unit_comparison : UnitComparison F G e (isoWhiskerRight e.unitIso F) :=
  fun _ => ⟨rfl, rfl⟩

variable {B : Type*} [Category B] (T : D ⥤ B)

/-- The target can retain extra structure such as a connection. Test
both directions of the counit there, before forgetting to sheaves. -/
def CounitComparison (ε : (e.inverse ⋙ e.functor) ⋙ T ≅ T) : Prop :=
  ∀ Y : D,
    (recover G ⋙ T).map ((onPresented F G e).counitIso.hom.app ((present G).obj Y)) =
      ε.hom.app Y ∧
    (recover G ⋙ T).map ((onPresented F G e).counitIso.inv.app ((present G).obj Y)) =
      ε.inv.app Y

theorem counit_comparison : CounitComparison F G e T (isoWhiskerRight e.counitIso T) := by
  intro Y
  exact ⟨congrArg T.map (recover_present G (e.counitIso.hom.app Y)),
    congrArg T.map (recover_present G (e.counitIso.inv.app Y))⟩

end
end GLCAffineCartier.Signed
