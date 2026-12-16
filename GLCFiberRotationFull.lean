import GLCFiberRotationNerve
import GLCCospanTerminal

/-! # An edge of the full span undercategory

The starting cocone is the canonical cofiber of the fiber projection.
Its image under postcomposition has precisely the original fiber tracks.
-/
open CategoryTheory CategoryTheory.Limits Preadditive HomologicalComplex Opposite
open CochainComplex CochainComplex.HomComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FiberRotation
open FiberCone
variable {A : Type v} [Category.{u} A] [Preadditive A]
  {F G : CochainComplex A ℤ}
variable (k : Type u) [Field k] [Linear k A]
open Simplicial SimplicialCategory CoherentNerve
variable (f : F ⟶ G) [HasHomotopyCofiber f] [HasHomotopyCofiber (π f)]
local notation "p" => π f
local notation "i" => mappingCone.inr (π f)
open scoped ZeroObject
open CoherentNerve.Span CoherentNerve.Span.Under
open FiberCone.Cospan.Terminal
variable [HasZeroObject (CochainComplex A ℤ)]
open ConeRotation (constant constant_face constant_post strict_triangle)

def zeroRotation : (mappingNerve (A := A) k) _⦋3⦌ :=
  letI := mappingSimplicialCategory (A := A) k
  let a : obj f ⟶ (0 : CochainComplex A ℤ) := 0
  let b : (0 : CochainComplex A ℤ) ⟶ mappingCone p := 0
  (diagram a b (comparison f) (constant (a ≫ b)) (constant_face _ 0)).tetrahedron

theorem zeroRotation_faces :
    letI := mappingSimplicialCategory (A := A) k
    let S := mappingNerve (A := A) k
    S.δ 0 (zeroRotation k f) = triangle (0 : (0 : CochainComplex A ℤ) ⟶ mappingCone p) (comparison f) ∧
    S.δ 1 (zeroRotation k f) = triangle (0 : obj f ⟶ mappingCone p) (comparison f) ∧
    S.δ 2 (zeroRotation k f) = Cospan.zeroTriangle k f ∧
    S.δ 3 (zeroRotation k f) = ConeTrack.zeroTriangle k p := by
  letI := mappingSimplicialCategory (A := A) k
  let a : obj f ⟶ (0 : CochainComplex A ℤ) := 0
  let b : (0 : CochainComplex A ℤ) ⟶ mappingCone p := 0
  have h : Three.post (comparison f) (constant (a ≫ b)) =
      constant (a ≫ (0 : (0 : CochainComplex A ℤ) ⟶ G)) := by
    rw [constant_post,Category.assoc,show b ≫ comparison f = 0 from zero_comp]
  have w := post_faces a b (comparison f) _ (constant_face (a ≫ b) 0)
    _ (constant_face _ 1) _ (show b ≫ comparison f = 0 from zero_comp) _ h (constant_face _ 0)
  exact ⟨w.1,w.2.1.trans (congrArg (fun d => triangle d (comparison f))
    (show a ≫ b = 0 from zero_comp)),w.2.2.1.trans (strict_triangle a _),
    w.2.2.2.trans (strict_triangle a b)⟩

private theorem front {S : SSet.{u}} (a : S _⦋3⦌) :
    S.map (Span.base 1).op a = S.δ 2 (S.δ 3 a) := by
  have h : Span.base 1 = SimplexCategory.δ 2 ≫ SimplexCategory.δ 3 := by
    ext j : 3; fin_cases j <;> rfl
  rw [h,op_comp,FunctorToTypes.map_comp_apply]
  rfl

def underEdge : (ConeTrack.spanUnder k p) _⦋1⦌ := by
  letI := mappingSimplicialCategory (A := A) k
  refine ⟨rotation k f,zeroRotation k f,?_,?_,?_⟩
  · refine (front (rotation k f)).trans ?_
    rw [(rotation_faces k f).2.2.2]
    exact (ConeTrack.coneTriangle_faces k p).1
  · refine (front (zeroRotation k f)).trans ?_
    rw [(zeroRotation_faces k f).2.2.2]
    exact (ConeTrack.zeroTriangle_faces k p).1
  rw [seam_face]
  change (mappingNerve k).δ 1 (rotation k f) = (mappingNerve k).δ 1 (zeroRotation k f)
  rw [(rotation_faces k f).2.1,(zeroRotation_faces k f).2.1]

theorem underEdge_target :
    letI := mappingSimplicialCategory (A := A) k
    (target (edge p) (edge (0 : obj f ⟶ (0 : CochainComplex A ℤ)))).app (op ⦋1⦌)
      (underEdge k f) = edge (comparison f) := by
  letI := mappingSimplicialCategory (A := A) k
  let S := mappingNerve (A := A) k
  have h : tailBlock 1 = SimplexCategory.δ 0 ≫ SimplexCategory.δ 0 := by
    ext j : 3; fin_cases j <;> rfl
  change S.map (tailBlock 1).op (rotation k f) = _
  rw [h,op_comp,FunctorToTypes.map_comp_apply]
  change (mappingNerve k).δ 0 ((mappingNerve k).δ 0 (rotation k f)) = _
  rw [(rotation_faces k f).1]
  exact (triangle_faces _ _).2.1

theorem underEdge_start :
    (ConeTrack.spanUnder k p).δ 1 (underEdge k f) = ConeTrack.coneCocone k p :=
  Joined.ext ((wing_face (1 : Fin 2) (rotation k f)).trans (rotation_faces k f).2.2.2)
    ((wing_face (1 : Fin 2) (zeroRotation k f)).trans (zeroRotation_faces k f).2.2.2)

abbrev original := (ConeTrack.spanUnder k p).δ 0 (underEdge k f)

theorem original_faces :
    (original k f).left = (fiberVertex k f).left ∧
    (original k f).right = (fiberVertex k f).right :=
  ⟨(wing_face (0 : Fin 2) (rotation k f)).trans (rotation_faces k f).2.2.1,
    (wing_face (0 : Fin 2) (zeroRotation k f)).trans (zeroRotation_faces k f).2.2.1⟩

theorem original_square :
    (original k f).left = (Cospan.square k f).app (op ⦋2⦌) ConeTrack.lower ∧
    (original k f).right = (Cospan.square k f).app (op ⦋2⦌) ConeTrack.upper :=
  ⟨(original_faces k f).1.trans (Cospan.squarePoint_faces k f).1,
    (original_faces k f).2.trans (Cospan.squarePoint_faces k f).2⟩

end GLCFoundations.FiberRotation
