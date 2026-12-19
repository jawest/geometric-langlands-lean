import GLCStairsTime
import GLCRayTest
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
universe u
namespace GLCFoundations.Stairs
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly Assembly.Union Tower
open FilteredField
open FieldStages.Weights.Telescope (naturals inclusion generator spine_ext assemble_gen)
variable {K S : SSet.{u+1}} {n m : ℕ}

open Ladder.Window
variable {J : Type u} [SmallCategory J] [IsFiltered J] [CountableCategory J]

/-- At every sufficiently large stage the common endpoint of the two
comma contraction prisms has an arrow to the actual chosen cap leg.
Both triangles commute in the comma category, including the higher
compatibilities obtained by precomposing with any arrow. -/
theorem factor_raise {i : J} (z x : Ladder.Fiber i (Ladder.sequence J)) :
    letI := Ladder.filtered (Ladder.onto J) i
    ∃ N, ∀ r ≥ N, ∃ p : Inside r (i,0),
      let y := StructuredArrow.mk (T:=Ladder.sequence J) (Y:=r) (toTop r p).1
      ∃ (f : x ⟶ y) (g : z ⟶ y) (l : (Ladder.raise z).obj x ⟶ y),
        (Ladder.fromId z).app x ≫ l = f ∧ (Ladder.fromPoint z).app x ≫ l = g := by
  letI := Ladder.filtered (Ladder.onto J) i
  obtain ⟨a,h⟩ := Ladder.hits (Ladder.onto J) (Ladder.tag x.hom)
  obtain ⟨b,k⟩ := Ladder.hits (Ladder.onto J) (Ladder.tag z.hom)
  refine ⟨max (max a b) (max x.right z.right + 1), fun r hr => ?_⟩
  have u := h r (by omega)
  have v := k r (by omega)
  let p : Inside r (i,0) := .inr ⟨show 0 < r from by omega,src _ u⟩
  let y := StructuredArrow.mk (T:=Ladder.sequence J) (Y:=r) (toTop r p).1
  have e := old _ p (show 0 < r from by omega) (src _ u)
  let f : x ⟶ y := StructuredArrow.homMk _ ((Ladder.lands _ _ u (by omega)).trans e.symm)
  let g : z ⟶ y := StructuredArrow.homMk _ ((Ladder.lands _ _ v (by omega)).trans e.symm)
  let l : (Ladder.raise z).obj x ⟶ y :=
    Ladder.connect (Ladder.left z x) f (Ladder.least z x y f g)
  exact ⟨p,f,g,l,Ladder.thin _ _,Ladder.thin _ _⟩

/-- Test preservation on a single actual sequential colimit. -/
theorem test_on_ray {T : SSet.{u+1}} [SSet.Quasicategory S] [SSet.Quasicategory T]
    (d : shape J ⟶ S) (p : S ⟶ T) {v : ConeData (Ladder.Slice.inclusion J ≫ d) 0}
    (hv : IsColimitVertex _ v) {x : ConeData d 0} (hx : IsColimitVertex d x) :
    IsColimitVertex (d ≫ p) (Spaces.applyCone p x) ↔
      IsColimitVertex ((Ladder.Slice.inclusion J ≫ d) ≫ p) (Spaces.applyCone p v) := by
  have r := (initial_iff d x).mp hx
  constructor
  · intro h
    exact Capped.change p r hv ((initial_iff (d ≫ p) _).mp h)
  intro h
  exact (initial_iff (d ≫ p) _).mpr (Capped.change p hv r h)

open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open FieldStages.Weights.Telescope
variable {k : Type u} [Field k] (d : shape J ⟶ ambient k)

/-- The actual signed telescope vertex works for the full indexing diagram. -/
theorem telescope :
    ∃ x : ConeData d 0, IsColimitVertex d x ∧
      x.tip = (Coherent.chosen (Ladder.Slice.inclusion J ≫ d)).tip := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  exact realize d _ (Coherent.universal _)

theorem mapped {A : Ch k} (good : PerfectNerve.Good A)
    {x : ConeData d 0} (hx : IsColimitVertex d x) :
    IsColimitVertex (d ≫ Spaces.toSpaces A) (Spaces.applyCone (Spaces.toSpaces A) x) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  letI := Spaces.quasicategory.{u}
  exact (test_on_ray d _ (Coherent.universal _) hx).mpr (Spaces.Bridge.sequential A _ good)

end GLCFoundations.Stairs
