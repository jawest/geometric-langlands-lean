import GLCRotationWhisker
import GLCSignedSpanLinear

/-! # The signed cone square in the actual coherent nerve -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex Preadditive
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.SignedSpan
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under SimplicialModule MappingFiber PathExtension EndpointPath ConeTrack
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G Z : CochainComplex A ℤ}
variable (f : F ⟶ G) (g : F ⟶ Z) [HasBinaryBiproduct G Z]
  [HasHomotopyCofiber (signed f g)]
local notation "D" => signed f g
local notation "P" => mappingCone (signed f g)

open ConeRotation

abbrev inclL : G ⟶ P := biprod.inl ≫ mappingCone.inr D
abbrev inclR : Z ⟶ P := biprod.inr ≫ mappingCone.inr D
abbrev seamMap : F ⟶ P := g ≫ inclR f g

/-- Add the constant diagonal to the canonical nullhomotopy of the difference. -/
def film : (M k P F) _⦋1⦌ :=
  conePath k D + (show (M k P F) _⦋1⦌ from
    (mappingUnitEquiv k F P (seamMap f g)).app (op ⦋1⦌) PUnit.unit)

theorem film_read : (simplexRead k F P 1).hom (film k f g) = mappingCone.inl D := by
  letI := mappingSimplicialCategory (A := A) k
  rw [film,map_add,conePath_read]
  change _ + (simplexRead k F P 1).hom (constant (seamMap f g)) = _
  rw [← constant_degen]
  have h : (simplexRead k F P 1).hom ((sHom F P).σ 0 (homEquiv' _ _ (seamMap f g))) = 0 :=
    simplexRead_degenerate k F P (n := 0) 0 _
  rw [h,add_zero]

theorem film_start :
    letI := mappingSimplicialCategory (A := A) k
    (sHom F P).δ 1 (film k f g) = homEquiv' _ _ (seamMap f g) := by
  letI := mappingSimplicialCategory (A := A) k
  change ((M k P F).δ 1).hom (film k f g) = _
  rw [film,map_add,conePath_src,zero_add]
  exact constant_face (seamMap f g) 1

theorem film_end :
    letI := mappingSimplicialCategory (A := A) k
    (sHom F P).δ 0 (film k f g) = homEquiv' _ _ (f ≫ inclL f g) := by
  letI := mappingSimplicialCategory (A := A) k
  have e : D ≫ mappingCone.inr D + seamMap f g = f ≫ inclL f g := by
    change (f ≫ biprod.inl - g ≫ biprod.inr) ≫ mappingCone.inr D +
      g ≫ biprod.inr ≫ mappingCone.inr D = f ≫ biprod.inl ≫ mappingCone.inr D
    rw [sub_comp,Category.assoc,Category.assoc,sub_add_cancel]
  have h : ((M k P F).δ 0).hom (constant (seamMap f g)) =
      (vertexHomEquiv k F P).symm (seamMap f g) := by
    rw [← mappingSimplicialCategory_vertex k]
    exact constant_face (seamMap f g) 0
  rw [mappingSimplicialCategory_vertex k]
  change ((M k P F).δ 0).hom (film k f g) = _
  rw [film,map_add,conePath_tgt]
  exact (congrArg (_ + ·) h).trans (by rw [← map_add,e])

def triL : (mappingNerve (A := A) k) _⦋2⦌ := by
  letI := mappingSimplicialCategory (A := A) k
  exact withPath f (inclL f g) (film k f g) (film_end k f g)

theorem triL_faces :
    letI := mappingSimplicialCategory (A := A) k
    (mappingNerve k).δ 2 (triL k f g) = edge f ∧
    (mappingNerve k).δ 0 (triL k f g) = edge (inclL f g) ∧
    (mappingNerve k).δ 1 (triL k f g) = edge (seamMap f g) := by
  letI := mappingSimplicialCategory (A := A) k
  exact withPath_faces f (inclL f g) (film k f g) (film_end k f g) _ (film_start k f g)

theorem triL_path :
    letI := mappingSimplicialCategory (A := A) k
    trianglePath (C := CochainComplex A ℤ) (triL k f g) = (film k f g) := by
  letI := mappingSimplicialCategory (A := A) k
  exact trianglePath_withPath f (inclL f g) (film k f g) (film_end k f g)

def triR : (mappingNerve (A := A) k) _⦋2⦌ := by
  letI := mappingSimplicialCategory (A := A) k
  exact withPath g (inclR f g) (constant (seamMap f g)) (constant_face _ 0)

theorem triR_faces :
    letI := mappingSimplicialCategory (A := A) k
    (mappingNerve k).δ 2 (triR k f g) = edge g ∧
    (mappingNerve k).δ 0 (triR k f g) = edge (inclR f g) ∧
    (mappingNerve k).δ 1 (triR k f g) = edge (seamMap f g) := by
  letI := mappingSimplicialCategory (A := A) k
  exact withPath_faces g (inclR f g) (constant (seamMap f g)) (constant_face _ 0) _ (constant_face _ 1)

theorem triR_path :
    letI := mappingSimplicialCategory (A := A) k
    trianglePath (C := CochainComplex A ℤ) (triR k f g) = (constant (seamMap f g)) := by
  letI := mappingSimplicialCategory (A := A) k
  exact trianglePath_withPath g (inclR f g) (constant (seamMap f g)) (constant_face _ 0)

theorem seam_eq : (mappingNerve k).δ 1 (triL k f g) = (mappingNerve k).δ 1 (triR k f g) :=
  (triL_faces k f g).2.2.trans (triR_faces k f g).2.2.symm

def reference : Δ[1] ⊗ Δ[1] ⟶ mappingNerve (A := A) k := glue _ _ (seam_eq k f g)

theorem reference_faces :
    (reference k f g).app (op ⦋2⦌) lower = triL k f g ∧
    (reference k f g).app (op ⦋2⦌) upper = triR k f g :=
  glue_triangles _ _ (seam_eq k f g)

abbrev Tip :=
  letI := mappingSimplicialCategory (A := A) k
  Span.Pair (edge f) (edge g) (point T) 0

def center : Tip k P f g := by
  letI := mappingSimplicialCategory (A := A) k
  refine ⟨⟨triL k f g,?_,?_⟩,⟨triR k f g,?_,?_⟩,?_⟩
  · erw [Span.base_zero]
    exact (triL_faces k f g).1
  · apply simplicialNerveVertices.injective
    rfl
  · erw [Span.base_zero]
    exact (triR_faces k f g).1
  · apply simplicialNerveVertices.injective
    rfl
  erw [seam_zero]
  exact seam_eq k f g

end GLCFoundations.SignedSpan
