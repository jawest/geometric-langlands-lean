import GLCLimitStages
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

/-- Ordinary sequential colimit on normalized homology. -/
def isColimit (a : PerfectNerve.Good A) : IsColimit (cone f n A) := by
  let G := forget (Mod k)
  letI := preservesSmallestFilteredColimits_of_preservesFilteredColimits (forget (Mod k))
  let R := stages f n A ⋙ G
  letI : ReflectsColimit (stages f n A) G := reflectsColimit_of_reflectsIsomorphisms _ _
  apply isColimitOfReflects G
  refine Nonempty.some ((Types.isColimit_iff_bijective_desc _).mpr ⟨?_,?_⟩)
  · intro x y
    obtain ⟨i,p,rfl⟩ := Types.Quot.jointly_surjective x
    obtain ⟨j,q,rfl⟩ := Types.Quot.jointly_surjective y
    intro e
    obtain ⟨N,l,r,h⟩ := (detect f n a (i := i) (j := j) p q).mp e
    have w : R.map (homOfLE l) p = R.map (homOfLE r) q := h
    exact (Types.Quot.map_ι (F := R) (f := homOfLE l) p).symm.trans
      ((congrArg (Types.Quot.ι R N) w).trans (Types.Quot.map_ι (F := R) (f := homOfLE r) q))
  intro x
  obtain ⟨i,y,h⟩ := represent f n a x
  exact ⟨Types.Quot.ι R i y,h⟩

def comparison (a : PerfectNerve.Good A) :
    Limits.colimit (stages f n A) ≅ mappingHomology k n A (telescope f) :=
  (colimit.isColimit _).coconePointUniqueUpToIso (isColimit f n a)

theorem on_leg (a : PerfectNerve.Good A) (i : ℕ) :
    colimit.ι (stages f n A) i ≫ (comparison f n a).hom = push n A (legMap f i) :=
  colimit.ι_desc (cone f n A) i

end GLCFoundations.FieldStages.Weights.Telescope.Compact
