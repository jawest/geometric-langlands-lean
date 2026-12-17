import GLCSupportDiagonal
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

namespace Rational
open SignedSpan.Rational (line)
open FieldStages.Rational (U)
open Mapping.Rational (unitEdge finite_line positive)

theorem unit_nonzero : unitEdge ≠ 0 := by
  intro h
  apply positive.2
  exact ⟨0,(map_zero _).trans h.symm⟩

/-- Exact support, tested on a nondegenerate rational 1-simplex. -/
theorem support_iff (j : Set ℕ) (s : Finset (Set ℕ)) :
    (∃ x, (put copies line s).app (op ⦋1⦌) x = moving j) ↔ j ∈ s := by
  constructor
  · rintro ⟨x,h⟩
    by_contra l
    have e := recover j
    rw [← h] at e
    change ((functor line).map (inc copies s) ≫ (functor line).map (outAt j)).app (op ⦋1⦌) x =
      unitEdge at e
    rw [← Functor.map_comp,omit_label s j l,post] at e
    apply unit_nonzero
    exact e.symm.trans (SignedCospan.res_zero ℚ line (op ⦋1⦌) x)
  intro h
  let i := FieldStages.leg copies s ⟨j,h⟩
  refine ⟨((functor line).map i).app (op ⦋1⦌) unitEdge,?_⟩
  have e : i ≫ inc copies s = inAt j := include_leg (sumFan copies) s ⟨j,h⟩
  change ((functor line).map i ≫ (functor line).map (inc copies s)).app (op ⦋1⦌) unitEdge = _
  rw [← Functor.map_comp,e]

theorem regression (c : ℕ → Finset (Set ℕ)) :
    Good line ∧
    ∃ j : Set ℕ, (¬ ∃ x, whole.σ 0 x = moving j) ∧
      (∃ x, (put copies line {j}).app (op ⦋1⦌) x = moving j) ∧
      ∀ n, ¬ ∃ x, (put copies line (c n)).app (op ⦋1⦌) x = moving j := by
  obtain ⟨j,h⟩ := diagonal c
  exact ⟨boundedFiniteFieldCohomology _ finite_line,j,nondegenerate j,
    (support_iff j _).mpr (Finset.mem_singleton_self _),fun n e => h n ((support_iff j _).mp e)⟩

end Rational

end GLCFoundations.FieldStages.Weights.FiniteSupport
