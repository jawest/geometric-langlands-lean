import GLCCylinderPointwise
import GLCCospanTerminal

/-!
# The original signed cofiber square is a pullback

We prove terminality by contracting all incoming mapping spaces in
the full cone category, with the same two coherent triangles.
-/
open CategoryTheory CategoryTheory.Limits Opposite Simplicial SimplicialCategory CochainComplex HomologicalComplex
open scoped ZeroObject
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.ConeRotation
open Cylinder CoherentNerve CoherentNerve.Span CoherentNerve.Span.Under
open FiberCone.Cospan.Terminal
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  {F G : CochainComplex A ℤ} (f : F ⟶ G)
  [HasHomotopyCofiber f] [HasHomotopyCofiber (mappingCone.inr f)]
  [HasZeroObject (CochainComplex A ℤ)]
local notation "g" => mappingCone.inr f

abbrev original : (full k g) _⦋0⦌ := (full k g).δ 1 (overEdge k f)

theorem original_faces :
    (original k f).left = ConeTrack.coneTriangle k f ∧
    (original k f).right = ConeTrack.zeroTriangle k f :=
  overEdge_start k f

theorem projection_iso :
    IsIso (classOf (mappingNerve k) ((source k g).app _ (overEdge k f))) := by
  letI := mappingSimplicialCategory (A := A) k
  rw [overEdge_source]
  exact (gen_iff (X := mappingNerve k) (qedge (comparison f))).mpr (comparison_iso k f)

theorem rotation_iso : IsIso (classOf (full k g) (overEdge k f)) :=
  source_reflects k g _ (projection_iso k f)

set_option maxHeartbeats 600000 in
theorem original_terminal :
    RightInitial (X := reverse (full k g)) (original k f) := by
  apply transfer k g (overEdge k f) (projection_iso k f)
  rw [overEdge_end]
  exact (fiber_terminal k g).2

theorem original_contracts (y : (full k g) _⦋0⦌) :
    Reflection.contracts (Reflection.incoming (S := full k g) y (original k f)) :=
  (original_terminal k f).2 y

/-- The pushout and pullback witnesses concern the very same two simplices. -/
theorem canonical_square :
    RightInitial (X := ConeTrack.spanUnder k f) (ConeTrack.coneCocone k f) ∧
    (original k f).left = (ConeTrack.coneCocone k f).left ∧
    (original k f).right = (ConeTrack.coneCocone k f).right ∧
    SSet.Quasicategory (full k g) ∧
    RightInitial (X := reverse (full k g)) (original k f) :=
  ⟨ConeTrack.cone_initial k f,(overEdge_start k f).1,(overEdge_start k f).2,
    full_quasi k g,original_terminal k f⟩

end GLCFoundations.ConeRotation
