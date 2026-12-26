import GLCStageJoin

/-! The comparison simplex is now a tetrahedron. Its mixed face moves by the actual path action. -/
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

variable (w : Track f g l) (b : T ⟶ U)

def tetraFrame : Frame U 3 where
  base := SSet.yonedaEquiv.symm (w.cone b)
  last := by apply simplicialNerveVertices.injective; rfl

theorem displayed {V : Ch k} (x : (tetraFrame w b).space V _⦋n⦌) :
    (N k).map (front 3 n).op (Cocones.read x.val) = w.cone b :=
  ((tetraFrame w b).front_eq V x).trans (Equiv.apply_symm_apply _ _)

def mixed : Track f (g ≫ b) (l ≫ b) where
  path := Three.post b w.path
  src := by
    have e := Three.post_end b w.path 1 _ w.start_eq
    rw [mappingSimplicialCategory_vertex k] at e
    exact e
  tgt := by
    have e := (Three.post_end b w.path 0 _ w.end_eq).trans
      (congrArg (homEquiv' _ _) (assoc _ _ _))
    rw [mappingSimplicialCategory_vertex k] at e
    exact e

theorem read_mixed :
    (mixed w b).read = w.read.comp (Cochain.ofHom b) (add_zero _) := w.post_readout b

theorem face : (N k).δ 2 (w.cone b) = (mixed w b).simplex :=
  (w.sides b).2.2.2

theorem mixed_change (c : U ⟶ V) (z : T ⟶ V) (hc : b ≫ c = z) :
    Three.post c (mixed w b).path = (mixed w z).path := by
  subst z
  apply edge_ext k V
  · exact (Three.post_end c _ 1 _ (mixed w b).start_eq).trans
      ((congrArg (homEquiv' _ _) (assoc l b c)).trans (mixed w (b ≫ c)).start_eq.symm)
  rw [(mixed w b).post_readout]
  change _ = (mixed w (b ≫ c)).read
  rw [read_mixed,read_mixed]
  apply Cochain.ext
  intro i j h
  rw [Cochain.comp_v _ _ _ i j j h (add_zero _),Cochain.comp_v _ _ _ i j j h (add_zero _),
    Cochain.comp_v _ _ _ i j j h (add_zero _)]
  simp only [Cochain.ofHom_v,HomologicalComplex.comp_f,assoc]

theorem path_visible {c : T ⟶ U} (h : w.cone b = w.cone c) :
    (mixed w b).read = (mixed w c).read := by
  have a : (mixed w b).simplex = (mixed w c).simplex := by
    rw [← face,← face,h]
  have eqt (x y : (SimplicialNerve (Ch k)) _⦋2⦌) (h : x = y) :
      HEq (trianglePath x) (trianglePath y) := by subst y; rfl
  have r := eqt _ _ a
  have e := eq_of_heq r
  rw [(mixed w b).recover,(mixed w c).recover] at e
  exact congrArg ((simplexRead k A U 1).hom) e

end Moving
end GLCFoundations.FilteredField.CoherentThree.Slice
