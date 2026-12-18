import GLCEnvelopePerfect
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex.Envelope
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] {X Y A : Ch k}
open Simplicial Opposite SimplicialCategory
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Cocones
open FieldStages.Weights (Direct.Data)
open FieldStages.Weights
open Spaces.Subsets (splice_sides sides)

/-- Coordinate inclusions split by genuine chain maps, even though
an arbitrary inclusion in the original diagram need not split. -/
def retract (X : Ch k) (s : Finset (Label X)) : X ⟶ obj (coord X s) :=
  (∑ j : s, pick j.val ≫ FieldStages.leg (F X) s j) ≫ assemble X s

theorem retract_eq (X : Ch k) (s : Finset (Label X)) :
    inc (coord X s) ≫ retract X s = 𝟙 _ :=
  (assoc _ _ _).symm.trans (readback_assemble X s)

theorem primitive {s : Finset (Label X)} {i j : ℤ} {x : X.X i} {y : X.X j}
    (h : (X.d i j).hom x = y) (e : y ∈ (coord X s).W j) :
    ∃ v ∈ (coord X s).W i, (X.d i j).hom v = y := by
  let p := retract X s ≫ inc (coord X s)
  refine ⟨(p.f i).hom x,((retract X s).f i).hom x |>.property,?_⟩
  change (p.f i ≫ X.d i j).hom x = y
  rw [p.comm]
  change (p.f j).hom ((X.d i j).hom x) = _
  rw [h]
  have u : inc (coord X s) ≫ p = inc (coord X s) := by
    unfold p
    rw [← assoc,retract_eq,id_comp]
  exact congrArg (fun f : obj (coord X s) ⟶ X => (f.f j).hom ⟨y,e⟩) u

namespace Test
open FiniteSubcomplex.Rational (early differential q h nonzero)
abbrev D := FiniteSubcomplex.Rational.disk
abbrev closure := coord D (support D early)

theorem regression :
    IsColimitVertex (nerveDiagram D) (canonical D) ∧
    IsColimitVertex (nerveDiagram D ≫ Spaces.toSpaces (obj early))
      (Spaces.applyCone (Spaces.toSpaces (obj early)) (canonical D)) ∧
    early < closure ∧ q ≠ 0 ∧
    (¬ ∃ v ∈ early.W (-2), (D.d (-2) (-1)).hom v = q) ∧
    ∃ v ∈ closure.W (-2), (D.d (-2) (-1)).hom v = q := by
  have a : early ≤ closure := enlarge early
  have e : q ∈ early.W (-1) := contains (Finset.mem_singleton_self _)
  have b := primitive (X := D) differential (a _ e)
  have c := FiniteSubcomplex.Rational.regression.2.2.2.2.1
  exact ⟨colimit D,perfect_colimit D _ (perfect early),
    lt_of_le_of_ne a (fun g => c (g.symm ▸ b)),nonzero,c,b⟩

end Test

end GLCFoundations.FiniteSubcomplex.Envelope
