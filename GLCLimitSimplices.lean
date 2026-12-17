import GLCLimitDescent
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Compact
open scoped Classical
open CochainComplex CoherentNerve
variable {k : Type u} [Field k] {F : ℕ → Ch k} (f : ∀ j, F j ⟶ F (j+1))
local notation "K" => HomotopyCategory (Mod k) (ComplexShape.up ℤ)
local notation "Q" => HomotopyCategory.quotient (Mod k) (ComplexShape.up ℤ)
variable {X : HomotopyCategory (Mod k) (ComplexShape.up ℤ)}
variable {A B U V W : Ch k} (n : ℕ)
open Opposite
open CategoryTheory.Abelian.DoldKan (N)

abbrev spaces (A : Ch k) : ℕ ⥤ SimplicialObject (Mod k) :=
  Functor.ofSequence f ⋙ (curry.obj (simplicialMapping (A := Mod k) k)).obj (op A)

/-- Ordinary sequential colimit of the simplicial modules of maps. -/
abbrev direct (A : Ch k) := Limits.colimit (spaces f A)

abbrev hom (n : ℕ) (Z : SimplicialObject (Mod k)) := (N.obj Z).homology n
abbrev effect {R S : SimplicialObject (Mod k)} (g : R ⟶ S) :=
  HomologicalComplex.homologyMap (N.map g) n

abbrev sourceCone (A : Ch k) : Cocone (stages f n A) :=
  (Filtered.H k (ComplexShape.down ℕ) n).mapCocone
    (N.mapCocone (colimit.cocone (spaces f A)))

def sourceColimit (A : Ch k) : IsColimit (sourceCone f n A) := by
  letI : (N (A := Mod k)).IsEquivalence :=
    inferInstanceAs (Abelian.DoldKan.equivalence (A := Mod k)).functor.IsEquivalence
  exact Filtered.homologyColimit (isColimitOfPreserves N (colimit.isColimit (spaces f A))) n

/-- Compare homology after forming the ordinary simplicial-module colimit
with the normalized homology of maps into the coherent telescope. -/
def afterColimit (a : PerfectNerve.Good A) :
    hom n (direct f A) ≅ mappingHomology k n A (telescope f) :=
  (sourceColimit f n A).coconePointUniqueUpToIso (isColimit f n a)

theorem after_leg (a : PerfectNerve.Good A) (i : ℕ) :
    effect n (colimit.ι (spaces f A) i) ≫ (afterColimit f n a).hom =
      push n A (legMap f i) :=
  (sourceColimit f n A).fac (cone f n A) i

def onSource (g : A ⟶ B) : spaces f B ⟶ spaces f A :=
  whiskerLeft (Functor.ofSequence f) ((curry.obj (simplicialMapping (A := Mod k) k)).map g.op)

theorem before_leg (g : A ⟶ B) (i : ℕ) :
    effect n (colimit.ι (spaces f B) i) ≫ effect n (colimMap (onSource f g)) =
      pull n g (F i) ≫ effect n (colimit.ι (spaces f A) i) := by
  change _ = effect n ((onSource f g).app i) ≫ _
  rw [effect,effect,effect,effect,← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp,← N.map_comp,← N.map_comp,ι_colimMap]

end GLCFoundations.FieldStages.Weights.Telescope.Compact
