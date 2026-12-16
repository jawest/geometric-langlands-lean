import GLCFiberRotationChain
import GLCFiberRotationPost
import GLCRotationNerve

/-! # The signed track and its postcomposition tetrahedron -/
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
open ConeTrack MappingFiber

theorem post_path :
    letI := mappingSimplicialCategory (A := A) k
    Three.post (comparison f) (conePath k p) = fiberPath f k := by
  letI := mappingSimplicialCategory (A := A) k
  rw [post_conePath]
  apply edge_ext k G
  · rw [(assigned_faces _ _ _ _).1,fiberPath_src]
  rw [assigned_read,fiberPath_read,inl_comparison]

theorem post_trianglePath :
    letI := mappingSimplicialCategory (A := A) k
    Three.post (comparison f) (trianglePath (C := CochainComplex A ℤ) (coneTriangle k p)) =
      trianglePath (C := CochainComplex A ℤ) (fiberTriangle f k) := by
  letI := mappingSimplicialCategory (A := A) k
  rw [fiberTriangle_path,coneTriangle_path]
  exact post_path k f

theorem comparison_iso :
    letI := mappingSimplicialCategory (A := A) k
    IsIso (gen (comparison f)) := by
  letI := mappingSimplicialCategory (A := A) k
  refine ⟨gen (lift f),?_,?_⟩
  · rw [← gen_comp,← gen_id]
    exact (mappingGen_eq_iff k _ _).mpr ⟨(homotopy f).symm⟩
  rw [← gen_comp,lift_comparison,gen_id]

private theorem end_eq :
    letI := mappingSimplicialCategory (A := A) k
    (sHom _ _).δ 0 (conePath k p) = homEquiv' _ _ (p ≫ i) := by
  letI := mappingSimplicialCategory (A := A) k
  rw [mappingSimplicialCategory_vertex k]
  exact conePath_tgt k p

def rotation : (mappingNerve (A := A) k) _⦋3⦌ :=
  letI := mappingSimplicialCategory (A := A) k
  (diagram p i (comparison f) (conePath k p) (end_eq k f)).tetrahedron

theorem rotation_faces :
    letI := mappingSimplicialCategory (A := A) k
    let S := mappingNerve (A := A) k
    S.δ 0 (rotation k f) = triangle i (comparison f) ∧
    S.δ 1 (rotation k f) = triangle (0 : obj f ⟶ mappingCone p) (comparison f) ∧
    S.δ 2 (rotation k f) = fiberTriangle f k ∧
    S.δ 3 (rotation k f) = coneTriangle k p := by
  letI := mappingSimplicialCategory (A := A) k
  have h : (sHom _ _).δ 1 (conePath k p) =
      homEquiv' _ _ (0 : obj f ⟶ mappingCone p) := by
    rw [mappingSimplicialCategory_vertex k,map_zero]
    exact conePath_src k p
  have e : (sHom _ _).δ 0 (fiberPath f k) = homEquiv' _ _ (p ≫ f) := by
    rw [mappingSimplicialCategory_vertex k]
    exact fiberPath_tgt f k
  exact post_faces p i (comparison f) _ (end_eq k f) _ h _ (inr_comparison f) _
    (post_path k f) e

end GLCFoundations.FiberRotation
