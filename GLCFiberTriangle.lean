import GLCFiberMapping
import GLCConeTriangle

/-! # The signed coherent fiber triangle -/
open CategoryTheory CategoryTheory.Limits Preadditive HomologicalComplex Opposite
open CochainComplex CochainComplex.HomComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FiberCone
open ConnectiveFiber
variable {A : Type v} [Category.{u} A] [Preadditive A]
  {F G : CochainComplex A ℤ} (f : F ⟶ G) [HasHomotopyCofiber f]

open TruncatedHom PathExtension SimplicialModule ConeTrack
variable (k : Type u) [Field k] [Linear k A] (K : CochainComplex A ℤ)
local notation "P" => postcompose (R := k) (F := K) f
local notation "B" => linearHomComplex k K G
local notation "Γ" => Abelian.DoldKan.Γ
local notation "N" => Abelian.DoldKan.N
open Simplicial SimplicialCategory AlgebraicTopology AlexanderWhitney CoherentNerve

def fiberPath := cochainEdge k (obj f) G (trace f)

theorem fiberPath_src :
    ((mappingModule k (obj f) G).δ 1).hom (fiberPath f k) = 0 := by
  let X := mappingModule k (obj f) G
  have h : includeN X 1 ≫ X.δ 1 = 0 :=
    DoldKan.HigherFacesVanish.inclusionOfMooreComplexMap (X := X) 0 0 (by decide)
  rw [fiberPath, cochainEdge, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, h]
  rfl

theorem fiberPath_read :
    (simplexRead k (obj f) G 1).hom (fiberPath f k) = trace f :=
  simplexRead_cochainEdge _ _ _ _

theorem edge_boundary (x : (mappingModule k K G) _⦋1⦌) :
    δ (-1) 0 ((simplexRead k K G 1).hom x) =
    (simplexRead k K G 0).hom (((mappingModule k K G).δ 0).hom x -
      ((mappingModule k K G).δ 1).hom x) := by
  have h := congrArg (fun m => m ≫ read B 0) (top_d (tr.obj B))
  dsimp only at h
  rw [Category.assoc,tr_d,← Category.assoc,Category.assoc] at h
  exact congrArg (fun m => ModuleCat.Hom.hom m x) h

theorem fiberPath_tgt :
    ((mappingModule k (obj f) G).δ 0).hom (fiberPath f k) =
      (vertexHomEquiv k _ _).symm (π f ≫ f) := by
  have h := edge_boundary k (obj f) (fiberPath f k)
  rw [fiberPath_read,trace_d,fiberPath_src,sub_zero,simplexRead_vertex] at h
  apply (vertexHomEquiv k _ _).injective
  rw [LinearEquiv.apply_symm_apply]
  exact Cochain.ofHom_injective h.symm

private theorem target_eq :
    letI := mappingSimplicialCategory (A := A) k
    (sHom _ _).δ 0 (fiberPath f k) = homEquiv' _ _ (π f ≫ f) := by
  letI := mappingSimplicialCategory (A := A) k
  rw [mappingSimplicialCategory_vertex k]
  exact fiberPath_tgt f k

/-- The coherent 2-simplex in the actual mapping nerve, with long edge zero. -/
def fiberTriangle : (mappingNerve (A := A) k) _⦋2⦌ := by
  letI := mappingSimplicialCategory (A := A) k
  exact withPath (π f) f (fiberPath f k) (target_eq f k)

theorem fiberTriangle_faces :
    letI := mappingSimplicialCategory (A := A) k
    (mappingNerve k).δ 2 (fiberTriangle f k) = edge (π f) ∧
    (mappingNerve k).δ 0 (fiberTriangle f k) = edge f ∧
    (mappingNerve k).δ 1 (fiberTriangle f k) = edge (0 : obj f ⟶ G) := by
  letI := mappingSimplicialCategory (A := A) k
  apply withPath_faces (π f) f (fiberPath f k) (target_eq f k)
  rw [mappingSimplicialCategory_vertex k, map_zero]
  exact fiberPath_src f k

theorem fiberTriangle_path :
    letI := mappingSimplicialCategory (A := A) k
    trianglePath (C := CochainComplex A ℤ) (fiberTriangle f k) = fiberPath f k := by
  letI := mappingSimplicialCategory (A := A) k
  exact trianglePath_withPath (π f) f (fiberPath f k) (target_eq f k)

end GLCFoundations.FiberCone
