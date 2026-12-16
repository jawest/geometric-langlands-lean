import GLCCospanContract
import GLCCospanFiberContraction

/-!
# Terminality of the signed square in the full cospan cone category

Use the right mapping space criterion in the simplicial opposite.
The contraction on the actual incoming space comes from the flag sweep.
The contraction on its path-fiber comparison target is separate.
-/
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
variable [HasHomotopyCofiber f] (d : (Cospan.fixed k T f 0) _⦋0⦌)

theorem mapsIn_contractible : Reflection.contracts (mapsIn k T f d) := by
  let z := reflectedInput k T f d
  exact Reflection.contracts_of_iso (leftIso k T f d)
    ⟨coneCenter k T f z,coneCylinder k T f z,coneCylinder_start k T f z,coneCylinder_end k T f z⟩

/-- Every object of the full category is allowed as the incoming endpoint. -/
theorem incoming_contractible (y : (full k f) _⦋0⦌) :
    Reflection.contracts (Reflection.incoming (S := full k f) y (fiberVertex k f)) := by
  obtain ⟨K,a,rfl⟩ := all_vertices k f y
  exact mapsIn_contractible k K f a

theorem initial_of_incoming {S : SSet.{u}} [SSet.Quasicategory S] {x : S _⦋0⦌}
    (h : ∀ y, Reflection.contracts (Reflection.incoming (S := S) y x)) :
    RightInitial (X := reverse S) x :=
  ⟨Reflection.reverse_quasi S,h⟩

/-- Terminal by duality of the right mapping space criterion. -/
theorem fiber_terminal :
    SSet.Quasicategory (full k f) ∧
      RightInitial (X := reverse (full k f)) (fiberVertex k f) := by
  letI := full_quasi k f
  exact ⟨full_quasi k f,initial_of_incoming (S := full k f) (x := fiberVertex k f)
    (incoming_contractible k f)⟩

/-- The associated ordinary initiality in the homotopy category of the opposite. -/
def opposite_ho_initial :
    IsInitial (Ho.obj (X := reverse (full k f)) (fiberVertex k f)) :=
  RightInitial.ho (fiber_terminal k f).2

end GLCFoundations.FiberCone.Cospan.Terminal
