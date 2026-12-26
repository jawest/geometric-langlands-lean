import GLCFilteredNormalized
import GLCFiberRotationPost
import GLCFiberTriangle

/-! A coherent triangle, its postcomposition cocone and the exact condition
for the specified tetrahedron to have three strict side faces. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.CoherentThree
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
open CoherentNerve CochainComplex CochainComplex.HomComplex ConeTrack ConeRotation
variable {k : Type u} [Field k] {A B T U P : Ch k} {f : A ⟶ B} {g : B ⟶ T} {l : A ⟶ T}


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


theorem start_eq : (sHom A T).δ 1 w.path = homEquiv' _ _ l := by
  rw [mappingSimplicialCategory_vertex k]
  exact w.src

def cone (p : T ⟶ U) : (mappingNerve (A:=ModuleCat.{u} k) k) _⦋3⦌ :=
  (FiberRotation.diagram f g p w.path w.end_eq).tetrahedron

theorem sides (p : T ⟶ U) :
    let t := w.cone p
    (mappingNerve k).δ 3 t = w.simplex ∧
    (mappingNerve k).δ 0 t = triangle g p ∧
    (mappingNerve k).δ 1 t = triangle l p ∧
    (mappingNerve k).δ 2 t =
      withPath f (g ≫ p) (Three.post p w.path)
        ((Three.post_end p w.path 0 _ w.end_eq).trans (congrArg (homEquiv' _ _) (assoc _ _ _))) := by
  have e := FiberRotation.post_faces f g p w.path w.end_eq l w.start_eq _ rfl _
    rfl ((Three.post_end p w.path 0 _ w.end_eq).trans (congrArg (homEquiv' _ _) (assoc _ _ _)))
  exact ⟨e.2.2.2,e.1,e.2.1,e.2.2.1⟩

theorem post_readout (p : T ⟶ U) :
    (simplexRead k A U 1).hom (Three.post p w.path) =
      w.read.comp (Cochain.ofHom p) (add_zero _) :=
  ConeTrack.post_read k p w.path

theorem strict_iff (p : T ⟶ U) :
    (mappingNerve k).δ 2 (w.cone p) = triangle f (g ≫ p) ↔
      Three.post p w.path = constant (f ≫ g ≫ p) := by
  rw [(w.sides p).2.2.2,← strict_triangle]
  constructor
  · have eqt (x y : (SimplicialNerve (Ch k)) _⦋2⦌) (h : x = y) :
        HEq (trianglePath x) (trianglePath y) := by subst y; rfl
    intro e
    have r := eqt _ _ e
    have d := eq_of_heq r
    rw [trianglePath_withPath,trianglePath_withPath] at d
    exact d
  intro h
  have aux (x y : (sHom A U) _⦋1⦌)
      (a : (sHom A U).δ 0 x = homEquiv' _ _ (f ≫ g ≫ p))
      (b : (sHom A U).δ 0 y = homEquiv' _ _ (f ≫ g ≫ p)) (r : x = y) :
      withPath f (g ≫ p) x a = withPath f (g ≫ p) y b := by subst y; rfl
  exact aux _ _ _ _ h

theorem strict_of_zero (p : T ⟶ U) (h : l ≫ p = f ≫ g ≫ p)
    (z : w.read.comp (Cochain.ofHom p) (add_zero _) = 0) :
    (mappingNerve k).δ 2 (w.cone p) = triangle f (g ≫ p) := by
  apply (w.strict_iff p).mpr
  apply edge_ext k U
  · exact (Three.post_end p w.path 1 l w.start_eq).trans
      ((congrArg (homEquiv' _ _) h).trans (constant_face _ 1).symm)
  rw [w.post_readout,z,← constant_degen]
  exact (simplexRead_degenerate k A U 0 _).symm

end Track
end GLCFoundations.FilteredField.CoherentThree
