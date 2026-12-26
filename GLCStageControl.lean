import GLCStageRead

/-! A compatible family of actual lifts, and the full boundary test with moving front faces. -/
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
open Signed

abbrev E := family D frames
abbrev q := view D frames
abbrev cocone := Stage.through q ((probes Y).mapCocone c)

def lifted (i : ℕ) : (E.obj i) _⦋0⦌ :=
  ((frames i).extend Y).app (op ⦋0⦌) (put 0 ((vertexHomEquiv ℚ Y Y).symm (route i)))

theorem lifted_tip (i : ℕ) : (q.app i).app _ (lifted i) =
    put 0 ((vertexHomEquiv ℚ Y Y).symm (route i)) :=
  congrFun (NatTrans.congr_app ((frames i).section_eq Y) _) _

theorem lifted_step {i j : ℕ} (a : i ⟶ j) : (E.map a).app _ (lifted i) = lifted j := by
  by_cases h : i = j
  · subst j; rw [Subsingleton.elim a (𝟙 _),E.map_id]; rfl
  have b : E.map a = q.app i ≫ post Y (D.map a) ≫ (frames j).extend Y :=
    dif_neg h
  rw [b]
  change ((frames j).extend Y).app _ ((post Y (D.map a)).app _
    ((q.app i).app _ (lifted i))) = _
  rw [lifted_tip]
  refine congrArg (((frames j).extend Y).app (op ⦋0⦌)) ?_
  exact (post_vertex (route i) (D.map a)).trans
    (congrArg (fun b : Y ⟶ Y => put 0 ((vertexHomEquiv ℚ Y Y).symm b)) (advance a))

theorem inside (i : ℕ) (x : (E.obj i) _⦋n⦌) :
    (N ℚ).δ 2 ((N ℚ).map (front 3 n).op (Cocones.read x.val)) =
      (tracks i).simplex :=
  (congrArg ((N ℚ).δ 2) (displayed actual (route i) x)).trans (face actual (route i))

theorem paired {i j : ℕ} (a : i ⟶ j) (x : (E.obj i) _⦋n⦌) :
    let y := (E.map a).app _ x
    (N ℚ).δ 2 ((N ℚ).map (front 3 n).op (Cocones.read x.val)) = (tracks i).simplex ∧
    (N ℚ).δ 2 ((N ℚ).map (front 3 n).op (Cocones.read y.val)) = (tracks j).simplex ∧
    Three.post (D.map a) (tracks i).path = (tracks j).path ∧
    (q.app j).app _ y = (post Y (D.map a)).app _ ((q.app i).app _ x) :=
  ⟨inside _ x,inside _ _,change_path a,congrFun (NatTrans.congr_app (q.naturality a) _) x⟩

theorem same_leg {i j : ℕ} (a : i ⟶ j) :
    (cocone.ι.app i).app _ (lifted i) = (cocone.ι.app j).app _ (lifted j) := by
  have h := congrFun (NatTrans.congr_app (cocone.w a) _) (lifted i)
  change (cocone.ι.app j).app _ ((E.map a).app _ (lifted i)) = _ at h
  rw [lifted_step] at h
  exact h.symm

local instance sizes : HasColimitsOfSize.{0,0} SSet.{1} :=
  hasColimitsOfSizeOfUnivLE.{1,1} _

theorem boundary_test : Covers (colimMap q) := all_shells D frames

theorem iso_test : IsIso (colimit.desc E cocone) := by
  let i := (colimit.isColimit E).coconePointUniqueUpToIso comparison
  change IsIso i.hom
  infer_instance

end Test

end Moving
end GLCFoundations.FilteredField.CoherentThree.Slice
