import GLCSignedCospanSquare

/-! # Precomposition of both arms and both tracks in all simplicial degrees -/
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
open Reflection (mirror)
variable (t : SimplexCategoryᵒᵖ)

theorem armL :
    letI := mappingSimplicialCategory (A := A) k
    (arm (center k f g).left (first 0)).app t (direct t) =
      (mappingUnitEquiv k P G (legL f g)).app t PUnit.unit := by
  letI := mappingSimplicialCategory (A := A) k
  change ((triL k f g).map _ _).app t
    (mirror (route (i := first 0) 1 (direct t) (clock t 0))) = _
  rw [shortRoute]
  exact same_val (x := first 1) (y := last 1) (triL_faces k f g).1
    rfl rfl rfl rfl (direct t)

theorem trackL (b : I.{u}.obj t) :
    letI := mappingSimplicialCategory (A := A) k
    (Span.track (center k f g).left (first 0)).app t (direct t,b) =
      ((M k P F).map b.down.op).hom (film k f g) := by
  letI := mappingSimplicialCategory (A := A) k
  change ((triL k f g).map _ _).app t (mirror (route (i := first 0) 0 (direct t) b)) = _
  rw [longRoute]
  refine Eq.trans ?_ (congrArg ((sHom P F).map b.down.op) (triL_path k f g))
  exact congrFun (((triL k f g).map (pt (src 0)) (pt (tag (first 0)))).naturality
    b.down.op) intervalFlag

theorem shortL (x : (M k T P).obj t) :
    letI := mappingSimplicialCategory (A := A) k
    (sHomComp (op G) (op P) (op T)).app t ((arm (center k f g).left (first 0)).app t (direct t),x) =
      res k T (biprod.fst : G ⊞ Z ⟶ G) t (res k T (π D) t x) := by
  letI := mappingSimplicialCategory (A := A) k
  rw [armL,← res_comp]
  exact res_unit k T (legL f g) t x

theorem armR :
    letI := mappingSimplicialCategory (A := A) k
    (arm (center k f g).right (first 0)).app t (direct t) =
      (mappingUnitEquiv k P Z (legR f g)).app t PUnit.unit := by
  letI := mappingSimplicialCategory (A := A) k
  change ((triR k f g).map _ _).app t
    (mirror (route (i := first 0) 1 (direct t) (clock t 0))) = _
  rw [shortRoute]
  exact same_val (x := first 1) (y := last 1) (triR_faces k f g).1
    rfl rfl rfl rfl (direct t)

theorem trackR (b : I.{u}.obj t) :
    letI := mappingSimplicialCategory (A := A) k
    (Span.track (center k f g).right (first 0)).app t (direct t,b) =
      ((M k P F).map b.down.op).hom (constant (seamMap f g)) := by
  letI := mappingSimplicialCategory (A := A) k
  change ((triR k f g).map _ _).app t (mirror (route (i := first 0) 0 (direct t) b)) = _
  rw [longRoute]
  refine Eq.trans ?_ (congrArg ((sHom P F).map b.down.op) (triR_path k f g))
  exact congrFun (((triR k f g).map (pt (src 0)) (pt (tag (first 0)))).naturality
    b.down.op) intervalFlag

theorem shortR (x : (M k T P).obj t) :
    letI := mappingSimplicialCategory (A := A) k
    (sHomComp (op Z) (op P) (op T)).app t ((arm (center k f g).right (first 0)).app t (direct t),x) =
      res k T (biprod.snd : G ⊞ Z ⟶ Z) t (res k T (π D) t x) := by
  letI := mappingSimplicialCategory (A := A) k
  rw [armR,← res_comp]
  exact res_unit k T (legR f g) t x

set_option maxHeartbeats 450000
theorem longR (b : I.{u}.obj t) (x : (M k T P).obj t) :
    letI := mappingSimplicialCategory (A := A) k
    (sHomComp (op F) (op P) (op T)).app t ((Span.track (center k f g).right (first 0)).app t (direct t,b),x) =
      res k T g t (res k T biprod.snd t (res k T (π D) t x)) := by
  letI := mappingSimplicialCategory (A := A) k
  have h : ((M k P F).map b.down.op).hom (constant (seamMap f g)) =
      (mappingUnitEquiv k P F (seamMap f g)).app t PUnit.unit :=
    (congrFun ((mappingUnitEquiv k P F (seamMap f g)).naturality b.down.op) PUnit.unit).symm
  rw [trackR,h,← res_comp k T (π D),← res_comp]
  exact res_unit k T (seamMap f g) t x

theorem longL (b : I.{u}.obj t) (x : (M k T P).obj t) :
    letI := mappingSimplicialCategory (A := A) k
    (sHomComp (op F) (op P) (op T)).app t ((Span.track (center k f g).left (first 0)).app t (direct t,b),x) =
      (show (M k T F).obj t from (FiberCone.whisker k T D).app t (x,b)) +
      res k T g t (res k T biprod.snd t (res k T (π D) t x)) := by
  letI := mappingSimplicialCategory (A := A) k
  rw [← longR k T f g t b x,trackR,trackL,film,map_add]
  change composeSimplex k T P F (n := t.unop.len) (_ + _) x = _
  rw [composeSimplex,TensorProduct.add_tmul,map_add]
  rfl

end GLCFoundations.SignedCospan
