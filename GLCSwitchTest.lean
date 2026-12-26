import GLCSwitchPaths
import GLCSwitchLift
import GLCTerminalTest

/-! Two different tetrahedron choices detected on 03 merge after a nonmonic rational transition. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.CoherentThree.Slice
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
open CoherentNerve CochainComplex CochainComplex.HomComplex ConeTrack ConeRotation
variable {k : Type u} [Field k] {A B T P : Ch k} {f : A ⟶ B} {g : B ⟶ T} {l : A ⟶ T}

open HigherRight MonoidalCategory PathExtension EndpointPath
open CoherentNerve.Cocones CoherentNerve.Cocones.Assembly
open CoherentNerve.Span (reverse turn clock)
open SimplicialModule
open FieldStages.Mapping (Space)
variable {K L : SSet.{u+1}}

local instance : SimplicialCategory (Ch k) := mappingSimplicialCategory k
variable {U V W Q : Ch k} {w : Track f g l}


namespace Moving
variable {p n : ℕ}

namespace Test.Swap
open Signed Example Marked Diamond

def changeOne (t : R Y Y ⟶ (frames 1).space Y)
    (h : t ≫ (frames 1).observe Y = 𝟙 _) : Selection D frames where
  lift := Function.update x.lift 1 t
  law := by
    intro i
    by_cases a : i = 1
    · subst i
      rw [Function.update_self]
      exact h
    rw [Function.update_of_ne a]
    exact x.law i

theorem alternate :
    ∃ y : Selection D frames, (∀ i, i ≠ 1 → y.lift i = x.lift i) ∧
      (induced x e03).lift 1 ≠ (induced y e03).lift 1 ∧ x.lift 1 ≠ y.lift 1 := by
  let b := long negId ≫ route 1
  let a := ambient (frames 1) e03
  have w : SSet.yonedaEquiv (Marked.face (frames 1) e03).base = edge b := by
    have g : (Marked.face (frames 1) e03).base = (Frame.Pair.common (frames 1)).base := by
      change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4)) ≫
        (frames 1).base = Frame.Pair.edge03 ≫ Frame.Pair.δ₂ ≫ (frames 1).base
      rw [CategoryTheory.Functor.map_comp,assoc]
    rw [g]
    exact actual_edge 1
  obtain ⟨v,hv,diff⟩ := EdgeWitness.other b _ w actual Signed.different ((induced x e03).lift 1)
  obtain ⟨t,h,q⟩ := a.lift_section Reflect.edgeClosure v hv
  let y := changeOne t h
  have ht : y.lift 1 = t := by
    change Function.update x.lift 1 t 1 = _
    rw [Function.update_self]
  have ne : x.lift 1 ≫ a.restrict Y ≠ y.lift 1 ≫ a.restrict Y := by
    rw [ht,q]
    exact diff
  exact ⟨y,fun _ i => Function.update_of_ne i _ _,ne,
    fun e => ne (congrArg (fun f => f ≫ a.restrict Y) e)⟩

local instance sizes : HasColimitsOfSize.{0,0} SSet.{1} :=
  hasColimitsOfSizeOfUnivLE.{1,1} _

theorem nonmonic :
    ¬ Mono (D.map step) ∧
    score (δ (-1) 0 (tracks 0).read) = -1 ∧ score (δ (-1) 0 (tracks 1).read) = 1 ∧
    ∃ y : Selection D frames, (induced x e03).lift 1 ≠ (induced y e03).lift 1 ∧
      x.lift 1 ≠ y.lift 1 ∧ x.lift 1 ≫ x.stages.map step = y.lift 1 ≫ x.stages.map step ∧
      (x.switchTo x).app 1 ≠ (x.switchTo y).app 1 ∧
      colimMap (x.switchTo y) ≫ colimMap (y.switchTo x) = 𝟙 _ := by
  obtain ⟨y,_,h,ne⟩ := alternate
  have law (z : Selection D frames) : z.lift 1 ≫ (frames 1).observe Y = 𝟙 _ := z.law 1
  refine ⟨nonmono,signs.1,signs.2.1,y,h,ne,?_,?_,(x.canonical y).hom_inv_id⟩
  · have u : x.stages.map step =
        (frames 1).observe Y ≫ post Y (D.map step) ≫ x.lift 2 := dif_neg (by decide)
    rw [u,← assoc (x.lift 1),← assoc (y.lift 1),law x,law y]
  intro h
  have r := congrArg (fun m : (frames 1).space Y ⟶ (frames 1).space Y => x.lift 1 ≫ m) h
  change x.lift 1 ≫ (frames 1).observe Y ≫ x.lift 1 =
    x.lift 1 ≫ (frames 1).observe Y ≫ y.lift 1 at r
  rw [← assoc,law x,id_comp,← assoc,law x,id_comp] at r
  exact ne r

end Test.Swap

end Moving
end GLCFoundations.FilteredField.CoherentThree.Slice
