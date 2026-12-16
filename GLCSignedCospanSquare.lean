import GLCRotationWhisker
import GLCSignedCospanLinear

/-! # The signed shifted cone square in the actual coherent nerve -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex Preadditive
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.SignedCospan
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under SimplicialModule PathExtension EndpointPath
open FiberCone FiberCone.Cospan FiberCone.Cospan.Terminal
open ConeTrack (sumFilm lower upper glue glue_triangles)
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G Z : CochainComplex A ℤ}
variable (f : G ⟶ F) (g : Z ⟶ F) [HasBinaryBiproduct G Z]
  [HasHomotopyCofiber (signed f g)]
local notation "D" => signed f g
local notation "P" => FiberCone.obj (signed f g)

open ConeRotation

abbrev legL : P ⟶ G := π D ≫ biprod.fst
abbrev legR : P ⟶ Z := π D ≫ biprod.snd
abbrev seamMap : P ⟶ F := legR f g ≫ g

/-- Add the constant diagonal to the canonical nullhomotopy of the difference. -/
def film : (M k P F) _⦋1⦌ :=
  fiberPath D k + (show (M k P F) _⦋1⦌ from
    (mappingUnitEquiv k P F (seamMap f g)).app (op ⦋1⦌) PUnit.unit)

theorem film_read : (simplexRead k P F 1).hom (film k f g) = FiberCone.trace D := by
  letI := mappingSimplicialCategory (A := A) k
  rw [film,map_add,fiberPath_read]
  change _ + (simplexRead k P F 1).hom (constant (seamMap f g)) = _
  rw [← constant_degen]
  have h : (simplexRead k P F 1).hom ((sHom P F).σ 0 (homEquiv' _ _ (seamMap f g))) = 0 :=
    simplexRead_degenerate k P F (n := 0) 0 _
  rw [h,add_zero]

theorem film_start :
    letI := mappingSimplicialCategory (A := A) k
    (sHom P F).δ 1 (film k f g) = homEquiv' _ _ (seamMap f g) := by
  letI := mappingSimplicialCategory (A := A) k
  change ((M k P F).δ 1).hom (film k f g) = _
  rw [film,map_add,fiberPath_src,zero_add]
  exact constant_face (seamMap f g) 1

theorem film_end :
    letI := mappingSimplicialCategory (A := A) k
    (sHom P F).δ 0 (film k f g) = homEquiv' _ _ (legL f g ≫ f) := by
  letI := mappingSimplicialCategory (A := A) k
  have e : π D ≫ D + seamMap f g = legL f g ≫ f := by
    change π D ≫ (biprod.fst ≫ f - biprod.snd ≫ g) +
      (π D ≫ biprod.snd) ≫ g = (π D ≫ biprod.fst) ≫ f
    rw [comp_sub,Category.assoc,Category.assoc,sub_add_cancel]
  have h : ((M k P F).δ 0).hom (constant (seamMap f g)) =
      (vertexHomEquiv k P F).symm (seamMap f g) := by
    rw [← mappingSimplicialCategory_vertex k]
    exact constant_face (seamMap f g) 0
  rw [mappingSimplicialCategory_vertex k]
  change ((M k P F).δ 0).hom (film k f g) = _
  rw [film,map_add,fiberPath_tgt]
  exact (congrArg (_ + ·) h).trans (by rw [← map_add,e])

def triL : (mappingNerve (A := A) k) _⦋2⦌ := by
  letI := mappingSimplicialCategory (A := A) k
  exact withPath (legL f g) f (film k f g) (film_end k f g)

theorem triL_faces :
    letI := mappingSimplicialCategory (A := A) k
    (mappingNerve k).δ 2 (triL k f g) = edge (legL f g) ∧
    (mappingNerve k).δ 0 (triL k f g) = edge f ∧
    (mappingNerve k).δ 1 (triL k f g) = edge (seamMap f g) := by
  letI := mappingSimplicialCategory (A := A) k
  exact withPath_faces (legL f g) f (film k f g) (film_end k f g) _ (film_start k f g)

theorem triL_path :
    letI := mappingSimplicialCategory (A := A) k
    trianglePath (C := CochainComplex A ℤ) (triL k f g) = (film k f g) := by
  letI := mappingSimplicialCategory (A := A) k
  exact trianglePath_withPath (legL f g) f (film k f g) (film_end k f g)

def triR : (mappingNerve (A := A) k) _⦋2⦌ := by
  letI := mappingSimplicialCategory (A := A) k
  exact withPath (legR f g) g (constant (seamMap f g)) (constant_face _ 0)

theorem triR_faces :
    letI := mappingSimplicialCategory (A := A) k
    (mappingNerve k).δ 2 (triR k f g) = edge (legR f g) ∧
    (mappingNerve k).δ 0 (triR k f g) = edge g ∧
    (mappingNerve k).δ 1 (triR k f g) = edge (seamMap f g) := by
  letI := mappingSimplicialCategory (A := A) k
  exact withPath_faces (legR f g) g (constant (seamMap f g)) (constant_face _ 0) _ (constant_face _ 1)

theorem triR_path :
    letI := mappingSimplicialCategory (A := A) k
    trianglePath (C := CochainComplex A ℤ) (triR k f g) = (constant (seamMap f g)) := by
  letI := mappingSimplicialCategory (A := A) k
  exact trianglePath_withPath (legR f g) g (constant (seamMap f g)) (constant_face _ 0)

theorem seam_eq : (mappingNerve k).δ 1 (triL k f g) = (mappingNerve k).δ 1 (triR k f g) :=
  (triL_faces k f g).2.2.trans (triR_faces k f g).2.2.symm

def reference : Δ[1] ⊗ Δ[1] ⟶ mappingNerve (A := A) k := glue _ _ (seam_eq k f g)

theorem reference_faces :
    (reference k f g).app (op ⦋2⦌) lower = triL k f g ∧
    (reference k f g).app (op ⦋2⦌) upper = triR k f g :=
  glue_triangles _ _ (seam_eq k f g)

abbrev fixedSource : SSet.{max u v} :=
  letI := mappingSimplicialCategory (A := A) k
  Reflection.cones (edge f) (edge g) (point T)

abbrev reflectedFiber : SSet.{max u v} :=
  letI := mappingSimplicialCategory (A := A) k
  Span.fiber (edge f.op) (edge g.op) (point (op T))

def reflectIso : fixedSource k T f g ≅ reflectedFiber k T f g :=
  letI := mappingSimplicialCategory (A := A) k
  Reflection.cospanIso f g T

abbrev Tip := (reflectedFiber k T f g) _⦋0⦌

def apex : (fixedSource k P f g) _⦋0⦌ := by
  letI := mappingSimplicialCategory (A := A) k
  have hb : turn (Span.base 0) = SimplexCategory.δ 0 := by ext x : 3; fin_cases x <;> rfl
  have hs : turn (seam 0) = SimplexCategory.δ 1 := by ext x : 3; fin_cases x <;> rfl
  refine ⟨⟨triL k f g,?_,?_⟩,⟨triR k f g,?_,?_⟩,?_⟩
  · change (mappingNerve k).map (turn (Span.base 0)).op (triL k f g) = _
    rw [hb]
    exact (triL_faces k f g).2.1
  · exact (simplicialNerveVertices (C := CochainComplex A ℤ)).injective rfl
  · change (mappingNerve k).map (turn (Span.base 0)).op (triR k f g) = _
    rw [hb]
    exact (triR_faces k f g).2.1
  · exact (simplicialNerveVertices (C := CochainComplex A ℤ)).injective rfl
  change (mappingNerve k).map (turn (seam 0)).op (triL k f g) =
    (mappingNerve k).map (turn (seam 0)).op (triR k f g)
  rw [hs]
  exact seam_eq k f g

def center : Tip k P f g := (reflectIso k P f g).hom.app (op ⦋0⦌) (apex k f g)

end GLCFoundations.SignedCospan
