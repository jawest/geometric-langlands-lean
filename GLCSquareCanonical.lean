import GLCSquareCriterion
import GLCCylinderPullback
import GLCFiberRotationPushout

/-! # The two canonical squares as simplicial maps -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite Simplicial
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.Square
open Cylinder CoherentNerve CoherentNerve.Span CoherentNerve.Span.Under CoherentNerve.Reflection
open CochainComplex HomologicalComplex
variable {A : Type v} [Category.{u} A] [Preadditive A]
  (k : Type u) [Field k] [Linear k A]
  {F G : CochainComplex A ℤ} (f : F ⟶ G) [HasHomotopyCofiber f]
  [HasZeroObject (CochainComplex A ℤ)]

theorem cone_pushout : IsPushout (ConeTrack.cocone k f) :=
  (at_under (Q := ConeTrack.cocone k f) (ConeTrack.coneCocone k f) (ConeTrack.cocone_triangles k f).1.symm
    (ConeTrack.cocone_triangles k f).2.symm).mpr (ConeTrack.cone_initial k f)

theorem cone_pullback [HasHomotopyCofiber (mappingCone.inr f)] :
    IsPullback (ConeTrack.cocone k f) :=
  (at_over (Q := ConeTrack.cocone k f) (ConeRotation.original k f)
    ((ConeRotation.original_faces k f).1.trans (ConeTrack.cocone_triangles k f).1.symm)
    ((ConeRotation.original_faces k f).2.trans (ConeTrack.cocone_triangles k f).2.symm)).mpr
      (ConeRotation.original_terminal k f)

theorem fiber_pullback : IsPullback (FiberCone.Cospan.square k f) :=
  (at_over (Q := FiberCone.Cospan.square k f) (FiberCone.Cospan.Terminal.fiberVertex k f)
    (FiberCone.Cospan.squarePoint_faces k f).1 (FiberCone.Cospan.squarePoint_faces k f).2).mpr
      (FiberCone.Cospan.Terminal.fiber_terminal k f).2

theorem fiber_pushout [HasHomotopyCofiber (FiberCone.π f)] :
    IsPushout (FiberCone.Cospan.square k f) :=
  (at_under (Q := FiberCone.Cospan.square k f) (FiberRotation.original k f) (FiberRotation.original_square k f).1
    (FiberRotation.original_square k f).2).mpr (FiberRotation.original_initial k f)

end GLCFoundations.Square
