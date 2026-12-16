import GLCSignedCospanIncoming
import GLCSignedCospanContract
import GLCCospanTerminal
import GLCSquareField
import GLCSignedSpanInitial

/-! # Terminality in the full cospan cone category and the pullback criterion -/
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

variable [HasBinaryBiproduct G Z] [HasHomotopyCofiber (signed f g)]
  (d : (fixedSource k T f g) _⦋0⦌)
local notation "P" => FiberCone.obj (signed f g)

theorem mapsIn_contractible : Reflection.contracts (mapsIn k T f g d) :=
  Reflection.contracts_of_iso (leftIso k T f g d)
    (reflected_contractible k T f g (reflectedInput k T f g d))

theorem incoming_contractible (y : (full k f g) _⦋0⦌) :
    Reflection.contracts (Reflection.incoming (S := full k f g) y (fiberVertex k f g)) := by
  obtain ⟨K,a,rfl⟩ := all_vertices k f g y
  exact mapsIn_contractible k K f g a

theorem terminal :
    SSet.Quasicategory (full k f g) ∧
      RightInitial (X := reverse (full k f g)) (fiberVertex k f g) := by
  letI := full_quasi k f g
  exact ⟨full_quasi k f g,Terminal.initial_of_incoming (S := full k f g)
    (x := fiberVertex k f g) (incoming_contractible k f g)⟩

/-- The shifted signed cone gives a pullback with these two tracks. -/
theorem pullback : Square.IsPullback (reference k f g) := by
  letI := mappingSimplicialCategory (A := A) k
  exact (Square.at_over (Q := reference k f g) (fiberVertex k f g)
    (reference_faces k f g).1.symm (reference_faces k f g).2.symm).mpr (terminal k f g).2

theorem ends :
    letI := mappingSimplicialCategory (A := A) k
    Square.Ends (reference k f g) (edge f) (edge g) := by
  letI := mappingSimplicialCategory (A := A) k
  unfold Square.Ends Square.lo Square.hi
  rw [(reference_faces k f g).1,(reference_faces k f g).2]
  exact ⟨(triL_faces k f g).2.1,(triR_faces k f g).2.1⟩

theorem comparison (Q : Square.Diagram (mappingNerve (A := A) k))
    (h : letI := mappingSimplicialCategory (A := A) k
         Square.Ends Q (edge f) (edge g)) :
    ∃ a b, Square.Pre Q (reference k f g) a b ∧
      (Square.IsPullback Q ↔ IsIso (Cylinder.classOf (mappingNerve k) (Square.root a))) := by
  letI := mappingSimplicialCategory (A := A) k
  obtain ⟨a,b,e⟩ := Square.pre_exists h (ends k f g) (pullback k f g)
  exact ⟨a,b,e,Square.pullback_test k e (pullback k f g)⟩

end GLCFoundations.SignedCospan
