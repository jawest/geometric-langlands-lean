import GLCStageTetra
import GLCStagePair
import GLCTrackSigns

/-! A reflection followed by a nonmonic projection. The moving base is a tetrahedron. -/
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

namespace Test
open Signed Example Preadditive

abbrev Y := top negId
abbrev r := proj negId
abbrev s : HigherRight.Sample.L ⟶ Y := biprod.inl
abbrev e := r ≫ s
abbrev flip : Y ⟶ Y := e + e - 𝟙 Y

theorem sr : s ≫ r = 𝟙 _ := biprod.inl_fst
theorem er : e ≫ r = r := by rw [e,assoc,sr,comp_id]
theorem fixed : flip ≫ r = r := by
  rw [flip,sub_comp,add_comp,er,id_comp,add_sub_cancel_right]
theorem fold : flip ≫ e = e := by
  unfold e
  rw [← assoc,fixed]

abbrev D := Stage.sequence r s flip sr fixed
abbrev c := Stage.projectionCone r s flip sr fixed
abbrev step : (1 : ℕ) ⟶ 2 := homOfLE (by decide)

theorem nonmono : ¬ Mono (D.map step) := by
  change ¬ Mono e
  intro h
  apply different
  apply (cancel_mono e).mp
  rw [e,assoc,← assoc (short _),project_short,id_comp,← assoc,project_long]

def route (i : ℕ) : Y ⟶ Y := D.map (homOfLE (Nat.zero_le i))

theorem start : route 0 = 𝟙 Y := rfl
theorem next : route 1 = flip := rfl
theorem later : route 2 = e := rfl

theorem advance {i j : ℕ} (a : i ⟶ j) :
    route i ≫ D.map a = route j := by
  unfold route
  rw [← D.map_comp]
  exact congrArg (D.map) (Subsingleton.elim _ _)

abbrev frames (i : ℕ) : Frame Y 3 := tetraFrame actual (route i)
abbrev tracks (i : ℕ) := mixed actual (route i)

theorem change_path {i j : ℕ} (a : i ⟶ j) :
    Three.post (D.map a) (tracks i).path = (tracks j).path :=
  mixed_change actual (route i) (D.map a) (route j) (advance a)

def comparison : IsColimit (Stage.through (view D frames) ((probes Y).mapCocone c)) :=
  total D frames (c:=c) (Stage.absolute r s flip sr fixed (probes Y))

end Test

end Moving
end GLCFoundations.FilteredField.CoherentThree.Slice
