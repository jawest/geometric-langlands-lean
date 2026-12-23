import GLCSimplexFaces
import GLCAmitsurCanonicalFunctor

/-! Adjoin the appropriate stage algebra to each object of an actual
faces-only diagram. The resulting maps use the ring coface and the
coefficient coface, with their two functorialities checked separately. -/
open CategoryTheory
namespace GLCFaceStageExtension
open GLCSimplexFaces GLCAmitsurCofaceAlgebra GLCAmitsurCohomologyRows
open GLCAmitsurCanonicalDiagram GLCAmitsurCanonicalFunctor GLCAmitsurTotalNaturality
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
local notation "up" => ComplexShape.up ℕ

abbrev coeffMap {K L : Complex A} (f : K ⟶ L) (p : ℕ) :=
  (canonicalMap (B := B) f).comp p

theorem coeffMap_comp {K L N : Complex A} (f : K ⟶ L) (g : L ⟶ N) (p : ℕ) :
    coeffMap (B := B) f p ≫ coeffMap (B := B) g p = coeffMap (B := B) (f ≫ g) p :=
  (((tensorFunctor (scalarObj (A := A) (B := B) p)).mapHomologicalComplex up).map_comp f g).symm

variable (U : Faces ⥤ Complex A)

def twistFace (p : ℕ) (j : Fin (p+2)) :
    obj (B := B) (U.obj (level p)) p ⟶ obj (B := B) (U.obj (level (p+1))) (p+1) :=
  coface (B := B) (U.obj (level p)) p j ≫ coeffMap (B := B) (U.map (GLCSimplexFaces.face p j)) (p+1)

theorem pair_read (p : ℕ) (i : Fin (p+2)) (j : Fin (p+3)) :
    twistFace (B := B) U p i ≫ twistFace (B := B) U (p+1) j =
      coface (B := B) (U.obj (level p)) p i ≫
        coface (B := B) (U.obj (level p)) (p+1) j ≫
          coeffMap (B := B) (U.map (GLCSimplexFaces.face p i ≫ GLCSimplexFaces.face (p+1) j)) (p+2) := by
  unfold twistFace
  simp only [Category.assoc]
  have h := (canonicalMap (B := B) (U.map (GLCSimplexFaces.face p i))).face_comm (p+1) j
  change coface (B := B) (U.obj (level p)) (p+1) j ≫ _ =
    _ ≫ coface (B := B) (U.obj (level (p+1))) (p+1) j at h
  rw [← reassoc_of% h, coeffMap_comp, CategoryTheory.Functor.map_comp]

theorem twist_face_comm (p : ℕ) (i j : Fin (p+2)) (h : i≤j) :
    twistFace (B := B) U p i ≫ twistFace (B := B) U (p+1) j.succ =
      twistFace (B := B) U p j ≫ twistFace (B := B) U (p+1) i.castSucc := by
  rw [pair_read, pair_read, ← Category.assoc, coface_comm _ _ _ _ h, Category.assoc]
  have hf : GLCSimplexFaces.face p i ≫ GLCSimplexFaces.face (p+1) j.succ =
      GLCSimplexFaces.face p j ≫ GLCSimplexFaces.face (p+1) i.castSucc := by
    apply Subtype.ext
    exact SimplexCategory.δ_comp_δ h
  rw [hf]

/-- Stage extension for arbitrary strict faces-only coefficients. -/
def twist : Diagram A B where
  obj p := obj (B := B) (U.obj (level p)) p
  face := twistFace U
  face_comm := twist_face_comm U
  action p := action (U.obj (level p)) p
  respects p i r := by
    unfold twistFace
    rw [← Category.assoc, action_coface, Category.assoc]
    exact congrArg (fun z => coface (B := B) (U.obj (level p)) p i ≫ z)
      ((canonicalMap (B := B) (U.map (GLCSimplexFaces.face p i))).action_comm (p+1)
        (GLCAmitsurCofaceAlgebra.face A B (p+1) i r))

def twistMap {U V : Faces ⥤ Complex A} (f : U ⟶ V) : Map (twist (B := B) U) (twist (B := B) V) where
  comp p := coeffMap (B := B) (f.app (level p)) p
  face_comm p i := by
    change twistFace (B := B) U p i ≫ _ = _ ≫ twistFace (B := B) V p i
    unfold twistFace
    rw [Category.assoc, coeffMap_comp]
    have h := (canonicalMap (B := B) (f.app (level p))).face_comm p i
    change coface (B := B) (U.obj (level p)) p i ≫ _ =
      _ ≫ coface (B := B) (V.obj (level p)) p i at h
    rw [← Category.assoc, ← h, Category.assoc, coeffMap_comp, f.naturality (GLCSimplexFaces.face p i)]
  action_comm p a := (canonicalMap (B := B) (f.app (level p))).action_comm p a

end
end GLCFaceStageExtension
