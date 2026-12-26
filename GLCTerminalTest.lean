import GLCTerminalSystem
import GLCTerminalTetra
import GLCFaceFailure

/-! All three pairwise restrictions and all paths to the last point, with a signed moving example. -/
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

namespace Marked
variable {J : Type u} [PartialOrder J] {D : J ⥤ Ch k} {d : J → Frame T 3}
  (x : Selection D d)

theorem intersections :
    restrictAll x f013 ≫ (diagram x).map a03 = restrictAll x f023 ≫ (diagram x).map b03 ∧
    restrictAll x f013 ≫ (diagram x).map a13 = restrictAll x f123 ≫ (diagram x).map c13 ∧
    restrictAll x f023 ≫ (diagram x).map b23 = restrictAll x f123 ≫ (diagram x).map c23 :=
  ⟨(viaFace x a03).trans (viaFace x b03).symm,
   (viaFace x a13).trans (viaFace x c13).symm,
   (viaFace x b23).trans (viaFace x c23).symm⟩

theorem atPoint {a b : Marked 3} (f : a ⟶ b) :
    (restrictAll x a ≫ (diagram x).map f) ≫ (diagram x).map (toPoint b) =
      restrictAll x (point 3) := by
  rw [viaFace,viaFace]

end Marked

namespace Test.Terminal
open Signed Example Marked
abbrev system := Marked.diagram Diamond.x

theorem triangles_at (i : ℕ) :
    (Marked.face (frames i) f013).base = (triangles i).base ∧
    SSet.yonedaEquiv (Marked.face (frames i) f023).base = triangle (long negId) (route i) ∧
    SSet.yonedaEquiv (Marked.face (frames i) f123).base = triangle (short negId) (route i) := by
  refine ⟨front_face i,?_,?_⟩
  · change (N ℚ).map (𝟙 ⦋2⦌ ≫ SimplexCategory.δ (1 : Fin 4)).op (actual.cone (route i)) = _
    rw [id_comp]
    exact (actual.sides (route i)).2.2.1
  · change (N ℚ).map (𝟙 ⦋2⦌ ≫ SimplexCategory.δ (0 : Fin 4)).op (actual.cone (route i)) = _
    rw [id_comp]
    exact (actual.sides (route i)).2.1

def all_colimits (a : Marked 3) : IsColimit (tipCocone Diamond.x a c) :=
  Marked.universal Diamond.x a (t:=c) (Stage.absolute r s flip sr fixed (probes Y))

theorem signed :
    score (δ (-1) 0 (tracks 0).read) = -1 ∧ score (δ (-1) 0 (tracks 1).read) = 1 ∧
    (Marked.face (frames 0) f013).base ≠ (Marked.face (frames 1) f013).base ∧
    ¬ Mono (D.map step) ∧ Three.post e (tracks 0).path = Three.post e (tracks 1).path ∧
    (system.obj f123).map step ≫ (system.map c13).app 2 =
      (system.map c13).app 1 ≫ (system.obj e13).map step ∧
    system.map c23 ≫ (induced Diamond.x e23).project ≫ ((probes Y).mapCocone c).ι =
      (induced Diamond.x f123).project ≫ ((probes Y).mapCocone c).ι := by
  refine ⟨signs.1,signs.2.1,?_,nonmono,merge.1,(system.map c13).naturality step,
    Marked.compare Diamond.x c23 c⟩
  rw [(triangles_at 0).1,(triangles_at 1).1]
  exact distinct

end Test.Terminal

end Moving
end GLCFoundations.FilteredField.CoherentThree.Slice
