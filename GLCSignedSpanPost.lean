import GLCSignedSpanSquare

/-! # Postcomposition of both arms and both tracks in all simplicial degrees -/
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
variable (t : SimplexCategoryᵒᵖ)

theorem armL :
    letI := mappingSimplicialCategory (A := A) k
    (arm (center k f g).left (first 0)).app t (direct t) =
      (mappingUnitEquiv k G _ (inclL f g)).app t PUnit.unit := by
  letI := mappingSimplicialCategory (A := A) k
  let w := (center k f g).left
  change value w (d := 1) (at_mid w) (i := first 0) (direct t) (clock t 0) = _
  rw [value,shortRoute]
  exact same_val (x := first 1) (y := last 1) (triL_faces k f g).2.1
    (at_mid w) (at_tag w (first 0)) rfl rfl (direct t)

theorem trackL (b : I.{u}.obj t) :
    letI := mappingSimplicialCategory (A := A) k
    (Span.track (center k f g).left (first 0)).app t (direct t,b) =
      ((M k P F).map b.down.op).hom (film k f g) := by
  letI := mappingSimplicialCategory (A := A) k
  let w := (center k f g).left
  change value w (d := 0) (at_src w) (i := first 0) (direct t) b = _
  rw [value,longRoute]
  refine Eq.trans ?_ (congrArg ((sHom F P).map b.down.op) (triL_path k f g))
  exact congrFun (((triL k f g).map (pt (src 0)) (pt (tag (first 0)))).naturality
    b.down.op) intervalFlag

theorem shortL (x : (M k T P).obj t) :
    letI := mappingSimplicialCategory (A := A) k
    (sHomComp G P T).app t ((arm (center k f g).left (first 0)).app t (direct t),x) =
      res k T (biprod.inl : G ⟶ G ⊞ Z) t (res k T (mappingCone.inr D) t x) := by
  letI := mappingSimplicialCategory (A := A) k
  rw [armL,← res_comp]
  exact res_unit k T (inclL f g) t x

theorem armR :
    letI := mappingSimplicialCategory (A := A) k
    (arm (center k f g).right (first 0)).app t (direct t) =
      (mappingUnitEquiv k Z _ (inclR f g)).app t PUnit.unit := by
  letI := mappingSimplicialCategory (A := A) k
  let w := (center k f g).right
  change value w (d := 1) (at_mid w) (i := first 0) (direct t) (clock t 0) = _
  rw [value,shortRoute]
  exact same_val (x := first 1) (y := last 1) (triR_faces k f g).2.1
    (at_mid w) (at_tag w (first 0)) rfl rfl (direct t)

theorem trackR (b : I.{u}.obj t) :
    letI := mappingSimplicialCategory (A := A) k
    (Span.track (center k f g).right (first 0)).app t (direct t,b) =
      ((M k P F).map b.down.op).hom (constant (seamMap f g)) := by
  letI := mappingSimplicialCategory (A := A) k
  let w := (center k f g).right
  change value w (d := 0) (at_src w) (i := first 0) (direct t) b = _
  rw [value,longRoute]
  refine Eq.trans ?_ (congrArg ((sHom F P).map b.down.op) (triR_path k f g))
  exact congrFun (((triR k f g).map (pt (src 0)) (pt (tag (first 0)))).naturality
    b.down.op) intervalFlag

theorem shortR (x : (M k T P).obj t) :
    letI := mappingSimplicialCategory (A := A) k
    (sHomComp Z P T).app t ((arm (center k f g).right (first 0)).app t (direct t),x) =
      res k T (biprod.inr : Z ⟶ G ⊞ Z) t (res k T (mappingCone.inr D) t x) := by
  letI := mappingSimplicialCategory (A := A) k
  rw [armR,← res_comp]
  exact res_unit k T (inclR f g) t x

set_option maxHeartbeats 450000
theorem longR (b : I.{u}.obj t) (x : (M k T P).obj t) :
    letI := mappingSimplicialCategory (A := A) k
    (sHomComp F P T).app t ((Span.track (center k f g).right (first 0)).app t (direct t,b),x) =
      res k T g t (res k T biprod.inr t (res k T (mappingCone.inr D) t x)) := by
  letI := mappingSimplicialCategory (A := A) k
  have h : ((M k P F).map b.down.op).hom (constant (seamMap f g)) =
      (mappingUnitEquiv k F P (seamMap f g)).app t PUnit.unit :=
    (congrFun ((mappingUnitEquiv k F P (seamMap f g)).naturality b.down.op) PUnit.unit).symm
  rw [trackR,h,← res_comp k T biprod.inr,← res_comp]
  exact res_unit k T (seamMap f g) t x

theorem longL (b : I.{u}.obj t) (x : (M k T P).obj t) :
    letI := mappingSimplicialCategory (A := A) k
    (sHomComp F P T).app t ((Span.track (center k f g).left (first 0)).app t (direct t,b),x) =
      (show (M k T F).obj t from (whisker k T D).app t (x,b)) +
      res k T g t (res k T biprod.inr t (res k T (mappingCone.inr D) t x)) := by
  letI := mappingSimplicialCategory (A := A) k
  rw [← longR k T f g t b x,trackR,trackL,film,map_add]
  change composeSimplex k F P T (n := t.unop.len) x (_ + _) = _
  rw [composeSimplex,TensorProduct.tmul_add,map_add]
  rfl

end GLCFoundations.SignedSpan
