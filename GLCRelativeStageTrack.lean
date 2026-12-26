import GLCRelativeStageFaces
import GLCFiberTriangle

/-! The long edge runs from l to f ≫ g. Its top cochain has
differential (f ≫ g) - l. All three nerve faces are prescribed. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section
universe u v
namespace GLCFoundations.FilteredField.RelativeStage
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
variable {J : Type u} [SmallCategory J] [IsFiltered J] {i : J}

open CoherentNerve CochainComplex CochainComplex.HomComplex
open SimplicialModule
variable {k : Type u} [Field k] {A B T U : Ch k} {f : A ⟶ B} {g : B ⟶ T} {l : A ⟶ T}

abbrev Path (A T : Ch k) := (mappingModule k A T) _⦋1⦌

structure Track (f : A ⟶ B) (g : B ⟶ T) (l : A ⟶ T) where
  path : Path A T
  src : ((mappingModule k A T).δ 1).hom path = (vertexHomEquiv k _ _).symm l
  tgt : ((mappingModule k A T).δ 0).hom path = (vertexHomEquiv k _ _).symm (f ≫ g)

namespace Track
variable (w : Track f g l)
abbrev read := (simplexRead k A T 1).hom w.path

theorem differential : δ (-1) 0 w.read = Cochain.ofHom (f ≫ g) - Cochain.ofHom l := by
  rw [read,FiberCone.edge_boundary,w.src,w.tgt,map_sub,simplexRead_vertex,simplexRead_vertex,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem forced (h : f ≫ g ≠ l) : w.read ≠ 0 := by
  intro e
  have a := w.differential
  rw [e,δ_zero] at a
  exact h (Cochain.ofHom_injective (sub_eq_zero.mp a.symm))

local instance : SimplicialCategory (Ch k) := mappingSimplicialCategory k

theorem end_eq : (sHom A T).δ 0 w.path = homEquiv' _ _ (f ≫ g) := by
  rw [mappingSimplicialCategory_vertex k]
  exact w.tgt

def simplex : (mappingNerve (A:=ModuleCat.{u} k) k) _⦋2⦌ :=
  withPath f g w.path w.end_eq

theorem faces :
    (mappingNerve k).δ 2 w.simplex = edge f ∧
    (mappingNerve k).δ 0 w.simplex = edge g ∧
    (mappingNerve k).δ 1 w.simplex = edge l := by
  apply withPath_faces f g w.path w.end_eq
  rw [mappingSimplicialCategory_vertex k]
  exact w.src

theorem recover : trianglePath (C:=Ch k) w.simplex = w.path :=
  trianglePath_withPath f g w.path w.end_eq

theorem vertex (a : A ⟶ T) (b : T ⟶ U) :
    (((maps A).map b).app (op ⦋0⦌)).hom ((vertexHomEquiv k _ _).symm a) =
    (vertexHomEquiv k _ _).symm (a ≫ b) := by
  apply (vertexHomEquiv k A U).injective
  have h := vertexHomEquiv_naturality k (𝟙 A) b ((vertexHomEquiv k _ _).symm a)
  rw [LinearEquiv.apply_symm_apply,id_comp] at h
  rw [LinearEquiv.apply_symm_apply]
  exact h

end Track

end GLCFoundations.FilteredField.RelativeStage
