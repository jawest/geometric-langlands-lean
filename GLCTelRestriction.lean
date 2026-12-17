import GLCTelSign
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
open Sums
open PathExtension EndpointPath
open scoped ZeroObject
variable {F : ℕ → Ch k} {f : ∀ j, F j ⟶ F (j+1)}
open CochainComplex HomologicalComplex
variable (f)

/-- The inclusion is exactly the strings supported on some adjacent pair.
In particular no composite joining non-neighbours has been included. -/
theorem range_iff (z : naturals.{u} _⦋n⦌) :
    (∃ b, inclusion.app _ b = z) ↔
      ∀ i, z.down.obj i ≤ z.down.obj 0 + 1 := by
  constructor
  · rintro ⟨b,rfl⟩ i
    change b.atIndex i ≤ b.atIndex 0 + 1
    rw [Segment.atIndex,Segment.atIndex,b.first,Fin.val_zero]
    exact Nat.add_le_add_left (Fin.le_last (b.flag.toOrderHom i)) b.j
  intro h
  let j := z.down.obj 0
  let θ : ⦋n⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk
    ⟨fun i => ⟨z.down.obj i - j,by have u := h i; change _ < 2; unfold j; omega⟩,
      fun _ _ g => Nat.sub_le_sub_right (leOfHom (z.down.map (homOfLE g))) _⟩
  let b : Segment.{u} n := ⟨j,θ,Fin.ext (Nat.sub_self _)⟩
  refine ⟨b,ULift.ext _ _ ?_⟩
  apply ComposableArrows.ext _ (fun _ _ => Subsingleton.elim _ _)
  intro i
  exact Nat.add_sub_of_le (leOfHom (z.down.map (homOfLE (Fin.zero_le i))))

abbrev forgetComposites := Cocones.restrict inclusion (restriction f)

theorem restriction_lifts :
    Lifting.BeforeLast (forgetComposites f) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  intro n i hi
  exact Assembly.restrict_lifts inclusion (restriction f) hi

/-- The extra boundary lifting statement which would suffice to
transport this colimit to the strict diagram on the full ordinal. -/
theorem ordinal_of_covers (h : Assembly.Covers (forgetComposites f)) :
    ∃ x : (Cocones.under (extended f)) _⦋0⦌, (forgetComposites f).app _ x = cocone f ∧
      IsColimitVertex (extended f) x := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  obtain ⟨x,e⟩ := h.point (cocone f)
  refine ⟨x,e,Assembly.under_quasi _,fun y => (h.right x y).up ?_⟩
  rw [e]
  exact (colimit f).2 _

end GLCFoundations.FieldStages.Weights.Telescope
