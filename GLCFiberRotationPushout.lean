import GLCFiberRotationFull
import GLCFiberRotationTransfer
import GLCCylinderPointwise

/-! # The original signed fiber square is a pushout

Transport initiality in a full span undercategory of the mapping nerve
along any edge whose target projection is invertible in its homotopy
category. Apply this to the comparison out of the cone of π.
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
open Cylinder
variable (k : Type u) [Field k] [Linear k A]
open Simplicial SimplicialCategory CoherentNerve CoherentNerve.Span CoherentNerve.Span.Under

/-- No zero leg or cone assumption is needed for this transfer. -/
theorem initial_of_tip_iso {a b : (mappingNerve (A := A) k) _⦋1⦌}
    (e : (under a b) _⦋1⦌)
    (h : IsIso (classOf (mappingNerve k) ((target a b).app _ e)))
    (hi : RightInitial ((under a b).δ 1 e)) : RightInitial ((under a b).δ 0 e) := by
  letI : SSet.Quasicategory (mappingNerve (A := A) k) := mappingNerve_quasicategory k
  exact transfer_initial e (ConeRotation.nerve_witness k _ h) hi

variable (f : F ⟶ G) [HasHomotopyCofiber f] [HasHomotopyCofiber (π f)]
  [HasZeroObject (CochainComplex A ℤ)]
local notation "p" => π f
open scoped ZeroObject
open FiberCone.Cospan.Terminal

theorem original_initial : RightInitial (original k f) := by
  letI := mappingSimplicialCategory (A := A) k
  apply initial_of_tip_iso k (a := edge p) (b := edge (0 : obj f ⟶ (0 : CochainComplex A ℤ)))
    (underEdge k f)
  · rw [underEdge_target]
    exact (ConeRotation.gen_iff (X := mappingNerve k) (qedge (comparison f))).mpr
      (comparison_iso k f)
  rw [underEdge_start]
  exact ConeTrack.cone_initial k p

theorem original_contracts (y : (ConeTrack.spanUnder k p) _⦋0⦌) :
    Reflection.contracts (Right.space (original k f) y) :=
  (original_initial k f).2 y

/-- The terminal cone and initial cocone have the same two coherent triangles. -/
theorem canonical_square :
    SSet.Quasicategory (full k f) ∧
    RightInitial (X := reverse (full k f)) (fiberVertex k f) ∧
    (original k f).left = (fiberVertex k f).left ∧
    (original k f).right = (fiberVertex k f).right ∧
    RightInitial (original k f) :=
  ⟨(fiber_terminal k f).1,(fiber_terminal k f).2,(original_faces k f).1,
    (original_faces k f).2,original_initial k f⟩

end GLCFoundations.FiberRotation
