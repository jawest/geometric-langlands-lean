import GLCStageControl

/-! Apply the comparison directly to the changing mixed triangles as well. -/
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

def marked (w : Track f g l) : Frame T 2 :=
  ⟨diagram w,terminal_vertex w⟩

theorem marked_observe (w : Track f g l) (U : Ch k) :
    (marked w).observe U = inspect w U := rfl

namespace Test
open Signed

def triangles (i : ℕ) := marked (tracks i)

theorem front_face (i : ℕ) :
    SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 4)) ≫ (frames i).base =
      (triangles i).base := by
  apply SSet.yonedaEquiv.injective
  change SSet.yonedaEquiv (SSet.stdSimplex.map _ ≫ SSet.yonedaEquiv.symm _) =
    SSet.yonedaEquiv (SSet.yonedaEquiv.symm _)
  rw [Equiv.apply_symm_apply]
  change (N ℚ).map (𝟙 ⦋2⦌ ≫ SimplexCategory.δ (2 : Fin 4)).op (actual.cone (route i)) = _
  rw [id_comp]
  exact face actual (route i)

theorem distinct : (triangles 0).base ≠ (triangles 1).base := by
  intro h
  have a : (tracks 0).simplex = (tracks 1).simplex := SSet.yonedaEquiv.symm.injective h
  have eqt (x y : (SimplicialNerve (Ch ℚ)) _⦋2⦌) (h : x = y) :
      HEq (trianglePath x) (trianglePath y) := by subst y; rfl
  have b := eqt _ _ a
  have e := eq_of_heq b
  rw [(tracks 0).recover,(tracks 1).recover] at e
  exact signs.2.2.1 (congrArg ((simplexRead ℚ HigherRight.Sample.L Y 1).hom) e)

theorem face_step {i j : ℕ} (a : i ⟶ j) :
    (family D triangles).map a ≫ inspect (tracks j) Y =
      inspect (tracks i) Y ≫ post Y (D.map a) ∧
    Three.post (D.map a) (tracks i).path = (tracks j).path :=
  ⟨square D triangles a,change_path a⟩

def face_colimit :
    IsColimit (Stage.through (view D triangles) ((probes Y).mapCocone c)) :=
  total D triangles (c:=c) (Stage.absolute r s flip sr fixed (probes Y))

end Test

end Moving
end GLCFoundations.FilteredField.CoherentThree.Slice
