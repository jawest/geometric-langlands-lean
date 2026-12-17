import GLCSupportStrict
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

/-- Diagonalize even against sequences that are not increasing. -/
theorem diagonal (c : ℕ → Finset (Set ℕ)) : ∃ j : Set ℕ, ∀ n, j ∉ c n := by
  let U : Set (Set ℕ) := ⋃ n, ↑(c n)
  have h : U.Countable := Set.countable_iUnion fun n => (c n).countable_toSet
  by_cases e : U.Nonempty
  · obtain ⟨f,r⟩ := h.exists_eq_range e
    let d := {n | n ∉ f n}
    refine ⟨d,fun n u => ?_⟩
    have y : d ∈ U := Set.mem_iUnion.mpr ⟨n,u⟩
    rw [r] at y
    obtain ⟨m,l⟩ := y
    have z : m ∈ d ↔ m ∉ d := by
      change (m ∉ f m) ↔ _
      rw [l]
    exact (iff_not_self z)
  exact ⟨∅,fun n l => e ⟨∅,Set.mem_iUnion.mpr ⟨n,l⟩⟩⟩

theorem no_countable_cofinal (c : ℕ → Finset (Set ℕ)) :
    ¬ ∀ s : Finset (Set ℕ), ∃ n, s ≤ c n := by
  obtain ⟨j,h⟩ := diagonal c
  intro p
  obtain ⟨n,e⟩ := p {j}
  exact h n (Finset.singleton_subset_iff.mp e)

namespace Rational
open SignedSpan.Rational (line)
open FieldStages.Rational (U)
open Mapping.Rational (unitEdge finite_line positive)

abbrev copies : Set ℕ → Ch ℚ := fun _ => model U
abbrev whole := (functor line).obj (∐ copies)
abbrev inAt (j : Set ℕ) : model U ⟶ ∐ copies := Sigma.ι copies j
def outAt (j : Set ℕ) : ∐ copies ⟶ model U :=
  Sigma.desc (f := copies) fun i => if i = j then 𝟙 _ else 0

theorem select (i j : Set ℕ) : inAt i ≫ outAt j = if i = j then 𝟙 _ else 0 :=
  Sigma.ι_desc _ _

theorem omit_label (s : Finset (Set ℕ)) (j : Set ℕ) (h : j ∉ s) :
    inc copies s ≫ outAt j = 0 := by
  apply Sigma.hom_ext
  intro i
  change FieldStages.leg copies s i ≫ _ = _
  have a : FieldStages.leg copies s i ≫ inc copies s = inAt i.val :=
    include_leg (sumFan copies) s i
  have e : i.val ≠ j := fun r => h (r ▸ i.property)
  rw [← assoc,a,select,if_neg e,comp_zero]

abbrev moving (j : Set ℕ) : whole _⦋1⦌ :=
  ((functor line).map (inAt j)).app _ unitEdge

theorem recover (j : Set ℕ) : ((functor line).map (outAt j)).app (op ⦋1⦌) (moving j) =
    unitEdge := by
  change ((functor line).map (inAt j) ≫ (functor line).map (outAt j)).app (op ⦋1⦌) unitEdge = _
  rw [← Functor.map_comp,select,if_pos rfl,CategoryTheory.Functor.map_id]
  rfl

theorem nondegenerate (j : Set ℕ) : ¬ ∃ x, whole.σ 0 x = moving j := by
  rintro ⟨x,h⟩
  apply positive.2
  refine ⟨((functor line).map (outAt j)).app (op ⦋0⦌) x,?_⟩
  have e := (congrFun (((functor line).map (outAt j)).naturality
    (SimplexCategory.σ (0 : Fin 1)).op) x).symm
  refine e.trans ?_
  change ((functor line).map (outAt j)).app (op ⦋1⦌) (whole.σ 0 x) = _
  rw [h]
  exact recover j

end Rational

end GLCFoundations.FieldStages.Weights.FiniteSupport
