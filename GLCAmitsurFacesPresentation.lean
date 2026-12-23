import GLCFaceWordPresentation
import GLCAmitsurCohomologyRows

open CategoryTheory
namespace GLCAmitsurFacesPresentation
open GLCSimplexFaces GLCFaceWordNormal GLCFaceWordPresentation
open GLCAmitsurCohomologyRows
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

def system (D : Diagram A B) : System (Complex A) where
  obj := D.obj
  face := D.face
  comm := D.face_comm

/-- All strict ordinary Amitsur data have a faces-only presentation,
without an extra flatness or whole-injection hypothesis. -/
abbrev faces (D : Diagram A B) : Faces ⥤ Complex A :=
  presentation (system D)

theorem faces_generator (D : Diagram A B) (n : ℕ) (i : Fin (n+2)) :
    (faces D).map (GLCSimplexFaces.face n i) = D.face n i :=
  presentation_face (system D) n i

end
end GLCAmitsurFacesPresentation
