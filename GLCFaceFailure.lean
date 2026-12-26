import GLCFaceSigned
import GLCFaceContrast

/-! A section on edge 03 can invalidate the first naturality square even though it splits the observation. -/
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

namespace Test.Diamond
open Frame.Pair Signed Example Preadditive

abbrev first : (0 : ℕ) ⟶ 1 := homOfLE (by decide)

theorem twice : flip ≫ flip = 𝟙 Y := by
  change flip ≫ (e + e - 𝟙 Y) = _
  rw [comp_sub,comp_add,fold,comp_id]
  exact sub_sub_cancel _ _

theorem cancel_first {S : SSet.{1}} {a b : R Y Y ⟶ S}
    (h : post Y (D.map first) ≫ a = post Y (D.map first) ≫ b) : a = b := by
  have e := congrArg (fun m : R Y Y ⟶ S => post Y flip ≫ m) h
  change post Y flip ≫ post Y flip ≫ a = post Y flip ≫ post Y flip ≫ b at e
  rwa [← assoc,← assoc,post_comp,twice,post_id,id_comp,id_comp] at e

abbrev edgeRows (i : ℕ) := common (frames i)

def replace (t : R Y Y ⟶ (edgeRows 1).space Y)
    (h : t ≫ (edgeRows 1).observe Y = 𝟙 _) : Selection D edgeRows where
  lift := Function.update (joint x).lift 1 t
  law := by
    intro i
    by_cases a : i = 1
    · subst i
      rw [Function.update_self]
      exact h
    rw [Function.update_of_ne a]
    exact (joint x).law i

theorem failure :
    ∃ y : Selection D edgeRows, (∀ i, i ≠ 1 → y.lift i = (joint x).lift i) ∧
      (west x).stages.map first ≫ (LC (frames 1)).restrict Y ≠
        (LC (frames 0)).restrict Y ≫ y.stages.map first := by
  obtain ⟨t,h,n⟩ := EdgeWitness.other (long negId ≫ route 1) (edgeRows 1)
    (actual_edge 1) actual Signed.different ((joint x).lift 1)
  let y := replace t h
  refine ⟨y,fun _ a => Function.update_of_ne a _ _,?_⟩
  intro eq
  have ht : y.lift 1 = t := by
    change Function.update (joint x).lift 1 t 1 = _
    rw [Function.update_self]
  have v := ((west x).criterion y (fun i => LC (frames i)) first (by decide)).mp eq
  rw [ht] at v
  exact n (cancel_first v)

end Test.Diamond

end Moving
end GLCFoundations.FilteredField.CoherentThree.Slice
