import GLCDirectFinalCover
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 750000
noncomputable section
universe u
namespace GLCFoundations.CommaFinal
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly FilteredField
open CoherentNerve.Span (reverse clock turn)
open EndpointPath (I hold)
open PathExtension (endpoint)
open DirectFinal (Good contracted)
open Windows (Bounds part)
variable {J C D : Type u} [SmallCategory J] [SmallCategory C] [SmallCategory D]
  {S E : SSet.{u+1}} {t : SimplexCategoryᵒᵖ} {n m : ℕ}

variable (F : C ⥤ D)

/-- Collage of the represented profunctor D(-,F-). No quotient on mixed arrows. -/
inductive Bridge (F : C ⥤ D) where
  | low (d : D)
  | high (c : C)

open Bridge

def hom : Bridge F → Bridge F → Type u
  | low x, low y => x ⟶ y
  | low x, high y => x ⟶ F.obj y
  | high _, low _ => PEmpty
  | high x, high y => x ⟶ y

def unit : ∀ x, hom F x x
  | low x => 𝟙 x
  | high x => 𝟙 x

def mult : ∀ {x y z}, hom F x y → hom F y z → hom F x z
  | low _, low _, low _, f, g => f ≫ g
  | low _, low _, high _, f, g => f ≫ g
  | low _, high _, high _, f, g => f ≫ F.map g
  | high _, high _, high _, f, g => f ≫ g
  | high _, low _, _, f, _ => PEmpty.elim f
  | _, high _, low _, _, g => PEmpty.elim g

instance cat : SmallCategory (Bridge F) where
  Hom := hom F
  id := unit F
  comp := mult F
  id_comp := by
    intro x y f
    cases x <;> cases y <;> first | exact PEmpty.elim f | exact id_comp _
  comp_id := by
    intro x y f
    cases x <;> cases y <;> first | exact PEmpty.elim f | exact comp_id _ |
      simp [mult,unit]
  assoc := by
    intro x y z w f g k
    cases x <;> cases y <;> cases z <;> cases w <;>
      first | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim k |
        exact assoc _ _ _ | simp [mult,assoc]

def lower : D ⥤ Bridge F where
  obj := low
  map f := f

def upper : C ⥤ Bridge F where
  obj := high
  map f := f

def obj : Bridge F → D
  | low d => d
  | high c => F.obj c

def arrow : ∀ {x y}, hom F x y → (obj F x ⟶ obj F y)
  | low _, low _, f => f
  | low _, high _, f => f
  | high _, high _, f => F.map f
  | high _, low _, f => PEmpty.elim f

def project : Bridge F ⥤ D where
  obj := obj F
  map := arrow F
  map_id x := by cases x; rfl;exact F.map_id _
  map_comp := by
    intro x y z f g
    cases x <;> cases y <;> cases z <;>
      first | rfl | exact PEmpty.elim f | exact PEmpty.elim g | exact F.map_comp _ _

def old : Bridge F → Prop
  | low _ => False
  | high _ => True

theorem stays (c : C) (j : Bridge F) (f : high c ⟶ j) : old F j := by
  cases j
  · exact PEmpty.elim f
  trivial

theorem noTop [IsFiltered C] (h : Capped.NoWeakTop C) : Capped.NoWeakTop (Bridge F) := by
  intro x
  cases x with
  | low d =>
    obtain ⟨c⟩ := IsFiltered.nonempty (C:=C)
    exact ⟨high c,⟨fun f => PEmpty.elim f⟩⟩
  | high c =>
    obtain ⟨b,e⟩ := h c
    exact ⟨high b,e⟩

end GLCFoundations.CommaFinal
