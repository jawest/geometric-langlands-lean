import GLCRotationChain
import GLCRotationWhisker
import GLCFiberTriangle
import GLCConeCoconeMap

/-! # Rotation as an equivalence edge and a coherent tetrahedron -/

open CategoryTheory CategoryTheory.Limits Preadditive HomologicalComplex Opposite
open CochainComplex CochainComplex.HomComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.ConeRotation
open FiberCone
variable {A : Type v} [Category.{u} A] [Preadditive A]
  {F G K : CochainComplex A ℤ}

variable (k : Type u) [Field k] [Linear k A]
open Simplicial SimplicialCategory CoherentNerve
variable (f : F ⟶ G) [HasHomotopyCofiber f] [HasHomotopyCofiber (mappingCone.inr f)]
local notation "g" => mappingCone.inr f
local notation "P" => FiberCone.obj (mappingCone.inr f)
open MappingFiber TruncatedHom ConeTrack SimplicialModule

theorem pre_read (u : F ⟶ G) (s : (mappingModule k G K) _⦋1⦌) :
    letI := mappingSimplicialCategory (A := A) k
    (simplexRead k F K 1).hom (Three.pre u s) =
      (Cochain.ofHom u).comp ((simplexRead k G K 1).hom s) (zero_add _) := by
  letI := mappingSimplicialCategory (A := A) k
  have e : Three.pre u s = ((restrict k K u).app (op ⦋1⦌)).hom s :=
    congrFun (NatTrans.congr_app (precomposition k K u) _) s
  let B := linearHomComplex k G K
  let L := linearHomComplex k F K
  let p := precompose (R := k) (G := K) u
  have h : (restrict k K u).app (op ⦋1⦌) ≫ simplexRead k F K 1 =
      simplexRead k G K 1 ≫ p.f (-1) := by
    rw [restrict_eq]
    change (Abelian.DoldKan.Γ.map (ConnectiveFiber.tr.map p)).app _ ≫
      top (ConnectiveFiber.tr.obj L) 1 ≫ read L 1 =
      (top (ConnectiveFiber.tr.obj B) 1 ≫ read B 1) ≫ p.f _
    rw [← Category.assoc,top_map,Category.assoc,ConnectiveFiber.read_map,Category.assoc]
  rw [e]
  exact congrArg (fun m => ModuleCat.Hom.hom m s) h

theorem pre_path :
    letI := mappingSimplicialCategory (A := A) k
    Three.pre (comparison f) (fiberPath g k) = conePath k f := by
  letI := mappingSimplicialCategory (A := A) k
  apply edge_ext k (mappingCone f)
  · have e : (sHom P (mappingCone f)).δ 1 (fiberPath g k) =
        homEquiv' _ _ (0 : P ⟶ mappingCone f) := by
      rw [mappingSimplicialCategory_vertex k,map_zero]
      exact fiberPath_src g k
    have h := Three.pre_end (comparison f) (fiberPath g k) 1 _ e
    rw [comp_zero,mappingSimplicialCategory_vertex k,map_zero] at h
    exact h.trans (conePath_src k f).symm
  rw [pre_read,fiberPath_read,conePath_read]
  exact comparison_trace f

theorem pre_trianglePath :
    letI := mappingSimplicialCategory (A := A) k
    Three.pre (comparison f) (trianglePath (C := CochainComplex A ℤ) (fiberTriangle g k)) =
      trianglePath (C := CochainComplex A ℤ) (coneTriangle k f) := by
  letI := mappingSimplicialCategory (A := A) k
  rw [fiberTriangle_path,coneTriangle_path]
  exact pre_path k f

/-- Isomorphism in the homotopy category of the actual nerve. -/
theorem comparison_iso :
    letI := mappingSimplicialCategory (A := A) k
    IsIso (gen (comparison f)) := by
  letI := mappingSimplicialCategory (A := A) k
  refine ⟨gen (retraction f),?_,?_⟩
  · rw [← gen_comp,comparison_retraction,gen_id]
  rw [← gen_comp,← gen_id]
  exact (mappingGen_eq_iff k _ _).mpr ⟨(equivalence f).homotopyInvHomId⟩

/-- Witness both inverse laws by genuine 2-simplices. -/
theorem inverse_triangles :
    letI := mappingSimplicialCategory (A := A) k
    let S := mappingNerve (A := A) k
    ∃ a b : S _⦋2⦌, (S.δ 2 a = edge (comparison f) ∧ S.δ 0 a = edge (retraction f) ∧
      S.δ 1 a = edge (𝟙 F)) ∧
      S.δ 2 b = edge (retraction f) ∧ S.δ 0 b = edge (comparison f) ∧
      S.δ 1 b = edge (𝟙 P) := by
  letI := mappingSimplicialCategory (A := A) k
  obtain ⟨e,he,ht⟩ := (homotopy_iff_mappingEdge k (𝟙 P) (retraction f ≫ comparison f)).mp
    ⟨(equivalence f).homotopyInvHomId.symm⟩
  have h := triangle_faces (comparison f) (retraction f)
  rw [comparison_retraction] at h
  exact ⟨_,_,h,withPath_faces (retraction f) (comparison f) e ht _ he⟩

private theorem target :
    letI := mappingSimplicialCategory (A := A) k
    (sHom P (mappingCone f)).δ 0 (fiberPath g k) = homEquiv' _ _ (π g ≫ g) := by
  letI := mappingSimplicialCategory (A := A) k
  rw [mappingSimplicialCategory_vertex k]
  exact fiberPath_tgt g k

def rotation : (mappingNerve (A := A) k) _⦋3⦌ :=
  letI := mappingSimplicialCategory (A := A) k
  (diagram (comparison f) (π g) g (fiberPath g k) (target k f)).tetrahedron

theorem rotation_faces :
    letI := mappingSimplicialCategory (A := A) k
    let S := mappingNerve (A := A) k
    S.δ 0 (rotation k f) = fiberTriangle g k ∧
    S.δ 1 (rotation k f) = coneTriangle k f ∧
    S.δ 2 (rotation k f) = triangle (comparison f) (0 : P ⟶ mappingCone f) ∧
    S.δ 3 (rotation k f) = triangle (comparison f) (π g) := by
  letI := mappingSimplicialCategory (A := A) k
  have h : (sHom P (mappingCone f)).δ 1 (fiberPath g k) =
      homEquiv' _ _ (0 : P ⟶ mappingCone f) := by
    rw [mappingSimplicialCategory_vertex k,map_zero]
    exact fiberPath_src g k
  have e : (sHom F (mappingCone f)).δ 0 (conePath k f) = homEquiv' _ _ (f ≫ g) := by
    rw [mappingSimplicialCategory_vertex k]
    exact conePath_tgt k f
  exact whisker_faces (comparison f) (π g) g _ (target k f) _ h _ (comparison_π f) _
    (pre_path k f) e

end GLCFoundations.ConeRotation
