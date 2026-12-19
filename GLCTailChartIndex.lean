import GLCChartColimitTest
import GLCEnvelopeCovers
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.TailChart
open CoherentNerve CoherentNerve.Cocones Assembly
open Span.Under (RightInitial)
open Cylinder (Witness)
open FilteredField
open ChartColimit
open FiniteSubcomplex
open CategoryTheory.Limits
variable {S X Y K L : SSet.{u+1}} {k : Type u} [Field k]

/-- The head with its equalizer at height zero. Only the equalizer
continues up the ray. -/
structure Site (J : Type) where
  place : Index J
  height : ℕ
  valid : height = 0 ∨ place = top J

variable {J : Type}
instance : SmallCategory (Site J) where
  Hom x y := (x.place ⟶ y.place) × (x.height ⟶ y.height)
  id _ := (𝟙 _,𝟙 _)
  comp f g := (f.1 ≫ g.1,f.2 ≫ g.2)
  id_comp _ := Prod.ext (id_comp _) (id_comp _)
  comp_id _ := Prod.ext (comp_id _) (comp_id _)
  assoc _ _ _ := Prod.ext (assoc _ _ _) (assoc _ _ _)

def ray (J : Type) : ℕ ⥤ Site J where
  obj n := ⟨top J,n,Or.inr rfl⟩
  map f := (𝟙 _,f)
  map_comp _ _ := Prod.ext (id_comp _).symm rfl

def level (J : Type) : Site J ⥤ ℕ where
  obj x := x.height
  map f := f.2

def place (J : Type) : Site J ⥤ Index J where
  obj x := x.place
  map f := f.1

def up {x : Site J} {n : ℕ} (h : x.height ≤ n) : x ⟶ (ray J).obj n :=
  ⟨(finalPoint J).from _,homOfLE h⟩

theorem unique {x : Site J} {n : ℕ} (f g : x ⟶ (ray J).obj n) : f = g :=
  Prod.ext ((finalPoint J).hom_ext _ _) (Subsingleton.elim _ _)

instance : IsFiltered (Site J) where
  nonempty := ⟨(ray J).obj 0⟩
  cocone_objs x y := ⟨(ray J).obj (max x.height y.height),up (le_max_left ..),
    up (le_max_right ..),trivial⟩
  cocone_maps _ y _ _ := ⟨(ray J).obj y.height,up le_rfl,unique _ _⟩

theorem unbounded (J : Type) : Capped.NoWeakTop (Site J) :=
  fun x => ⟨(ray J).obj (x.height+1),⟨fun f => Nat.not_succ_le_self _ (leOfHom f.2)⟩⟩

theorem no_terminal (x : Site J) (h : IsTerminal x) : False := by
  obtain ⟨y,e⟩ := unbounded J x
  exact e.false (h.from y)

def stamp (n : ℕ) : Index J → ℕ
  | .of _ => 0
  | .star => n

def stage (J : Type) (n : ℕ) : Index J ⥤ Site J where
  obj x := ⟨x,stamp n x,by cases x; exact Or.inl rfl; exact Or.inr rfl⟩
  map {x y} f := (f,homOfLE (by
    cases x <;> cases y
    · exact le_rfl
    · exact Nat.zero_le _
    · cases f
    · exact le_rfl))
  map_id _ := Prod.ext rfl (Subsingleton.elim _ _)
  map_comp _ _ := Prod.ext rfl (Subsingleton.elim _ _)

theorem branches (n : ℕ) {i j : J} (h : i ≠ j) :
    (stage J n).map (line i) ≠ (stage J n).map (line j) ∧
    (stage J n).map (line i) ≫ (stage J n).map (WithTerminal.homFrom _) =
      (stage J n).map (line j) ≫ (stage J n).map (WithTerminal.homFrom _) :=
  ⟨fun e => (parallel h).1 (congrArg Prod.fst e),unique (n:=n) _ _⟩

def onShape {C D : Type} [SmallCategory C] [SmallCategory D] (F : C ⥤ D) :
    shape C ⟶ shape D where
  app _ x := ULift.up (x.down ⋙ F)
  naturality _ _ _ := rfl

end GLCFoundations.TailChart
