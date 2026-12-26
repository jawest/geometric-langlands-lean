import GLCFaceDiamond
import GLCStageFaces

/-! The signed tetrahedra use their existing top section, including on the nonmonic transition. -/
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
open Signed Frame.Pair

abbrev x := Selection.initial D frames
abbrev down03 : Test.E ⟶ (joint x).stages := leftMap x ≫ leftEdge x

theorem routes : down03 = rightMap x ≫ rightEdge x := natural_diamond x

theorem square {i j : ℕ} (a : i ⟶ j) :
    Test.E.map a ≫ down03.app j = down03.app i ≫ (joint x).stages.map a :=
  down03.naturality a

theorem actual_triangle (i : ℕ) :
    (left (frames i)).base = (triangles i).base := front_face i

theorem actual_edge (i : ℕ) : SSet.yonedaEquiv (common (frames i)).base =
    edge (Example.long negId ≫ route i) := by
  change SSet.yonedaEquiv (edge03 ≫ (left (frames i)).base) = _
  rw [actual_triangle]
  change (N ℚ).map (𝟙 ⦋1⦌ ≫ SimplexCategory.δ (1 : Fin 3)).op (tracks i).simplex = _
  rw [id_comp]
  exact (tracks i).faces.2.2

abbrev edgeCocone := Stage.through (joint x).project ((probes Y).mapCocone c)

def edgeColimit : IsColimit edgeCocone :=
  (joint x).universal (c:=c) (Stage.absolute r s flip sr fixed (probes Y))

theorem comparison : down03 ≫ edgeCocone.ι = Test.cocone.ι := by
  change down03 ≫ (joint x).project ≫ ((probes Y).mapCocone c).ι =
    x.project ≫ ((probes Y).mapCocone c).ι
  rw [← assoc,terminal x]

theorem sign_test :
    score (δ (-1) 0 (tracks 0).read) = -1 ∧
    score (δ (-1) 0 (tracks 1).read) = 1 ∧ ¬ Mono (D.map step) ∧
    Three.post e (tracks 0).path = Three.post e (tracks 1).path ∧
    Test.E.map step ≫ (rightMap x ≫ rightEdge x).app 2 =
      down03.app 1 ≫ (joint x).stages.map step := by
  refine ⟨signs.1,signs.2.1,nonmono,merge.1,?_⟩
  rw [← routes]
  exact square step

end Test.Diamond

end Moving
end GLCFoundations.FilteredField.CoherentThree.Slice
