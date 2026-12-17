import GLCSupportUnion
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open SimplicialCategory HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.FiniteSupport
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open PerfectNerve (Good)
variable {k : Type u} [Field k] {X Y A B : Ch k} {J : Type u}
open CochainComplex.HomComplex TruncatedHom ConnectiveFiber SimplicialModule
variable (F : J → Ch k)

variable (A : Ch k)
theorem small_simplex {i : SimplexCategoryᵒᵖ} (x : (small F A).obj i) :
    ∃ s, ∀ t, s ≤ t → (comparison F A ≫ takeAt F A t ≫ enter F A t).app i x = x := by
  obtain ⟨s,y,e⟩ := x.property
  have h : (enter F A s).app i y = x := Subtype.ext e
  refine ⟨s,fun t l => ?_⟩
  rw [← h]
  change (enter F A s ≫ comparison F A ≫ takeAt F A t ≫ enter F A t).app i y = _
  rw [← assoc,enter_comp,← assoc,agreeAt F l,step]

/-- Any horn in the union has a filler entirely in a finite stage, for
every source, including unbounded representatives. -/
theorem horn {n : ℕ} (i : Fin (n+2)) (a : (Λ[n+1,i] : SSet) ⟶ small F A) :
    ∃ s, ∃ g : Δ[n+1] ⟶ (functor A).obj ((diagram F).obj s),
      Λ[n+1,i].ι ≫ g ≫ enter F A s = a := by
  choose c hc using fun j : {j : Fin (n+2) // j ≠ i} =>
    small_simplex F A (a.app _ (SSet.horn.face i j.val j.property))
  let s := Finset.univ.sup c
  let b := a ≫ comparison F A ≫ takeAt F A s
  let X := mappingModule k A ((diagram F).obj s)
  refine ⟨s,SimplicialModule.extension X i b,?_⟩
  rw [← assoc,SimplicialModule.extension_restrict]
  apply SSet.horn.hom_ext
  intro j hj
  exact hc ⟨j,hj⟩ s (Finset.le_sup (f := c) (Finset.mem_univ _))

theorem small_kan : SSet.KanComplex (small F A) := by
  apply Spaces.kan_of_horns
  intro n i a
  obtain ⟨s,g,h⟩ := horn F A i a
  exact ⟨g ≫ enter F A s,h⟩

open MonoidalCategory PathExtension EndpointPath
variable {K : SSet.{u}} {s t : Finset J}

/-- Descent of a specified homotopy by projection onto the union of the
two supports. This works for arbitrary simplicial parameters. -/
theorem homotopy_descent (f : K ⟶ (functor A).obj ((diagram F).obj s))
    (g : K ⟶ (functor A).obj ((diagram F).obj t))
    (H : K ⊗ I ⟶ (functor A).obj (∐ F))
    (h : endpoint K 0 ≫ H = f ≫ put F A s) (l : endpoint K 1 ≫ H = g ≫ put F A t) :
    endpoint K 0 ≫ H ≫ takeAt F A (s ∪ t) =
      f ≫ (functor A).map ((diagram F).map (FieldStages.left s t)) ∧
    endpoint K 1 ≫ H ≫ takeAt F A (s ∪ t) =
      g ≫ (functor A).map ((diagram F).map (FieldStages.right s t)) := by
  constructor
  · rw [← assoc,h,assoc,agreeAt F (leOfHom (FieldStages.left s t))]
  rw [← assoc,l,assoc,agreeAt F (leOfHom (FieldStages.right s t))]

end GLCFoundations.FieldStages.Weights.FiniteSupport
