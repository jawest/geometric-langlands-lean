import GLCPathRectRetract
import GLCPathRectLift
import GLCRotationWhisker
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PathRect
open scoped Classical LinearPost
open CoherentNerve LinearPost
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}

/-- The actual strict functor on the category [2]. -/
def strictCone (g : Y ⟶ Z) (j : X ⟶ bundle g) : ComposableArrows (Obj k) 2 :=
  ComposableArrows.mk₂ j (start g)

def bridge (g : Y ⟶ Z) (j : X ⟶ bundle g) : (LinearPost.nerve k) _⦋3⦌ :=
  (ConeRotation.diagram j (proj g) g (walk g) (walk_end g)).tetrahedron

abbrev first (T : (LinearPost.nerve k) _⦋2⦌) :=
  raisePath (short01 T) (short12 T) (trianglePath T) (trianglePath_tgt T)

/-- Both triangles occur as actual faces of one tetrahedron. The other
faces exhibit the strict square over the first arrow and the evaluation
homotopy at the second arrow. -/
theorem bridge_faces (T : (LinearPost.nerve k) _⦋2⦌) :
    let g := short12 T
    let j := first T
    let z := bridge g j
    let N := LinearPost.nerve k
    N.δ 0 z = withPath (proj g) g (walk g) (walk_end g) ∧
    N.δ 1 z = T ∧ N.δ 2 z = strict (strictCone g j) ∧
    N.δ 3 z = triangle j (proj g) := by
  have h := ConeRotation.whisker_faces (first T) (proj (short12 T)) (short12 T)
    (walk _) (walk_end _) (start _) (walk_start _) (short01 T) rfl
    (trianglePath T) (raise_walk _ _ _ (trianglePath_tgt T)) (trianglePath_tgt T)
  exact ⟨h.1,h.2.1.trans (reconstruct T),h.2.2⟩

theorem edges (T : (LinearPost.nerve k) _⦋2⦌) :
    first T ≫ proj (short12 T) = short01 T ∧
    first T ≫ start (short12 T) = long02 T ∧
    pre (first T) (walk (short12 T)) = trianglePath T :=
  ⟨rfl,raise_start _ _ _ _ _ (trianglePath_src T),raise_walk _ _ _ _⟩

end GLCFoundations.PathRect
