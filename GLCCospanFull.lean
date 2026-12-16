import GLCCospanLeft
import GLCCospanDirection

/-! # All cones on the given cospan and their incoming mapping spaces -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FiberCone.Cospan.Terminal
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under SimplicialModule PathExtension EndpointPath
open ConeTrack (rightMaps rightIso)
open scoped ZeroObject
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G : CochainComplex A ℤ} (f : F ⟶ G)
  [HasZeroObject (CochainComplex A ℤ)]

/-- In degree n the two joined simplices have a common, varying n-simplex of sources. -/
abbrev full : SSet.{max u v} :=
  letI := mappingSimplicialCategory (A := A) k
  Reflection.over (edge f) (edge (0 : (0 : CochainComplex A ℤ) ⟶ G))

theorem full_quasi : SSet.Quasicategory (full k f) := by
  letI := mappingSimplicialCategory (A := A) k
  letI : SSet.Quasicategory (SimplicialNerve (CochainComplex A ℤ)) :=
    mappingNerve_quasicategory k
  exact Reflection.over_quasi (edge f) (edge (0 : (0 : CochainComplex A ℤ) ⟶ G))

def source : full k f ⟶ mappingNerve (A := A) k :=
  letI := mappingSimplicialCategory (A := A) k
  Reflection.source (edge f) (edge (0 : (0 : CochainComplex A ℤ) ⟶ G))

abbrev totalVertex (d : (Cospan.fixed k T f 0) _⦋0⦌) : (full k f) _⦋0⦌ :=
  letI := mappingSimplicialCategory (A := A) k
  Under.vertex d

theorem source_vertex (d : (Cospan.fixed k T f 0) _⦋0⦌) :
    letI := mappingSimplicialCategory (A := A) k
    (source k f).app _ (totalVertex k T f d) = Right.point T := by
  letI := mappingSimplicialCategory (A := A) k
  refine d.left.back.trans ?_
  change (mappingNerve k).map (turn (collapse 0)).op (Right.point T) = _
  rw [show turn (collapse 0) = 𝟙 _ from by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _,
    op_id,FunctorToTypes.map_id_apply]

theorem all_vertices (y : (full k f) _⦋0⦌) :
    ∃ (K : CochainComplex A ℤ) (d : (Cospan.fixed k K f 0) _⦋0⦌), totalVertex k K f d = y := by
  letI := mappingSimplicialCategory (A := A) k
  obtain ⟨Y,hY⟩ := (simplicialNerveVertices (C := CochainComplex A ℤ)).symm.surjective
    ((source k f).app _ y)
  have e : (reverse (mappingNerve k)).map (tailBlock 0).op y.left =
      (reverse (mappingNerve k)).map (collapse 0).op (Right.point Y) := by
    rw [show collapse 0 = 𝟙 _ from by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _,
      op_id,FunctorToTypes.map_id_apply]
    exact hY.symm
  exact ⟨Y,⟨⟨y.left,y.front,e⟩,⟨y.right,y.other,(same_tail y).symm.trans e⟩,y.shared⟩,rfl⟩

variable [HasHomotopyCofiber f] (d : (Cospan.fixed k T f 0) _⦋0⦌)

abbrev fiberVertex := totalVertex k (obj f) f (squarePoint k f)

abbrev mapsIn := Reflection.incoming (S := full k f) (totalVertex k T f d) (fiberVertex k f)

abbrev reflectedInput := (reflect k T f 0).hom.app (op ⦋0⦌) d

def leftIso : mapsIn k T f d ≅ coneMorphisms k T f (reflectedInput k T f d) :=
  letI := mappingSimplicialCategory (A := A) k
  let g : (0 : CochainComplex A ℤ) ⟶ G := 0
  Reflection.mapsIso (Reflection.overIso f g)
    (Reflection.overIso_vertex f g (obj f) (squarePoint k f))
    (Reflection.overIso_vertex f g T d)

def projection : mapsIn k T f d ⟶ rightMaps k (obj f) T :=
  (leftIso k T f d).hom ≫ coneProjection k T f (reflectedInput k T f d)

end GLCFoundations.FiberCone.Cospan.Terminal
