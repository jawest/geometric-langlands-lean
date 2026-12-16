import GLCCospanLeft
import GLCCospanDirection
import GLCSignedCospanRecord

/-! # All cones on the given cospan and their incoming mapping spaces -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.SignedCospan
open FiberCone FiberCone.Cospan
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under SimplicialModule PathExtension EndpointPath
open ConeTrack (rightMaps rightIso)
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G Z : CochainComplex A ℤ} (f : G ⟶ F) (g : Z ⟶ F)

/-- In degree n the two joined simplices have a common, varying n-simplex of sources. -/
abbrev full : SSet.{max u v} :=
  letI := mappingSimplicialCategory (A := A) k
  Reflection.over (edge f) (edge g)

theorem full_quasi : SSet.Quasicategory (full k f g) := by
  letI := mappingSimplicialCategory (A := A) k
  letI : SSet.Quasicategory (SimplicialNerve (CochainComplex A ℤ)) :=
    mappingNerve_quasicategory k
  exact Reflection.over_quasi (edge f) (edge g)

def source : full k f g ⟶ mappingNerve (A := A) k :=
  letI := mappingSimplicialCategory (A := A) k
  Reflection.source (edge f) (edge g)

abbrev totalVertex (d : (fixedSource k T f g) _⦋0⦌) : (full k f g) _⦋0⦌ :=
  letI := mappingSimplicialCategory (A := A) k
  Under.vertex d

theorem source_vertex (d : (fixedSource k T f g) _⦋0⦌) :
    letI := mappingSimplicialCategory (A := A) k
    (source k f g).app _ (totalVertex k T f g d) = Right.point T := by
  letI := mappingSimplicialCategory (A := A) k
  refine d.left.back.trans ?_
  change (mappingNerve k).map (turn (collapse 0)).op (Right.point T) = _
  rw [show turn (collapse 0) = 𝟙 _ from by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _,
    op_id,FunctorToTypes.map_id_apply]

theorem all_vertices (y : (full k f g) _⦋0⦌) :
    ∃ (K : CochainComplex A ℤ) (d : (fixedSource k K f g) _⦋0⦌), totalVertex k K f g d = y := by
  letI := mappingSimplicialCategory (A := A) k
  obtain ⟨Y,hY⟩ := (simplicialNerveVertices (C := CochainComplex A ℤ)).symm.surjective
    ((source k f g).app _ y)
  have e : (reverse (mappingNerve k)).map (tailBlock 0).op y.left =
      (reverse (mappingNerve k)).map (collapse 0).op (Right.point Y) := by
    rw [show collapse 0 = 𝟙 _ from by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _,
      op_id,FunctorToTypes.map_id_apply]
    exact hY.symm
  exact ⟨Y,⟨⟨y.left,y.front,e⟩,⟨y.right,y.other,(same_tail y).symm.trans e⟩,y.shared⟩,rfl⟩

variable [HasBinaryBiproduct G Z] [HasHomotopyCofiber (signed f g)]
  (d : (fixedSource k T f g) _⦋0⦌)
local notation "D" => signed f g
local notation "P" => FiberCone.obj (signed f g)

abbrev fiberVertex := totalVertex k P f g (apex k f g)

abbrev mapsIn := Reflection.incoming (S := full k f g) (totalVertex k T f g d) (fiberVertex k f g)

abbrev reflectedInput := (reflectIso k T f g).hom.app (op ⦋0⦌) d

/-- Reversing the entire overcategory sends each incoming left map to
a right map from the reflected fiber vertex to the given reflected cone. -/
def leftIso : mapsIn k T f g d ≅ reflectedMaps k T f g (reflectedInput k T f g d) :=
  letI := mappingSimplicialCategory (A := A) k
  Reflection.mapsIso (Reflection.overIso f g)
    (Reflection.overIso_vertex f g P (apex k f g))
    (Reflection.overIso_vertex f g T d)

set_option maxHeartbeats 1000000 in
theorem incoming_faces {n : ℕ} (x : (mapsIn k T f g d) _⦋n⦌) :
    (full k f g).map (SimplexCategory.const ⦋0⦌ ⦋n+1⦌ 0).op x.val = totalVertex k T f g d ∧
    (full k f g).δ 0 x.val = (full k f g).map (collapse n).op (fiberVertex k f g) :=
  Reflection.incoming_faces (S := full k f g) x

/-- The underlying arrow has direction T → Fib(D). -/
def projection : mapsIn k T f g d ⟶ rightMaps k P T :=
  letI := mappingSimplicialCategory (A := A) k
  (leftIso k T f g d).hom ≫ Under.project (center k f g) (reflectedInput k T f g d) ≫
    (Terminal.changeDirection k T D).hom

/-- Matching flags on the two sides in every degree. -/
theorem projection_read {n : ℕ} (x : (mapsIn k T f g d) _⦋n⦌) :
    letI := mappingSimplicialCategory (A := A) k
    inFlag k T D ((projection k T f g d).app (op ⦋n⦌) x) =
      Right.read (Under.arrow ((leftIso k T f g d).hom.app (op ⦋n⦌) x)) := by
  letI := mappingSimplicialCategory (A := A) k
  have e : projection k T f g d ≫ (rightIso k P T).hom =
      (leftIso k T f g d).hom ≫ Under.project (center k f g) (reflectedInput k T f g d) ≫
        (flagsIso (op P) (op T)).hom := by
    simp only [projection,Terminal.changeDirection,Iso.trans_hom,Iso.symm_hom,
      Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact congrArg ULift.down (congrFun (NatTrans.congr_app e (op ⦋n⦌)) x)

end GLCFoundations.SignedCospan
