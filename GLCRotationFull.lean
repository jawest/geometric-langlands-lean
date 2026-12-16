import GLCRotationNerve
import GLCCospanTerminal

/-!
# The comparison edge in the full category of cospan cones

The source is the original cofiber square viewed as a cone.
The target is the terminal shifted-cone square. Projecting gives
the comparison edge, with no change of its direction.
-/
open CategoryTheory CategoryTheory.Limits Preadditive HomologicalComplex Opposite
open CochainComplex CochainComplex.HomComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.ConeRotation
open FiberCone
variable {A : Type v} [Category.{u} A] [Preadditive A]
  {F G K : CochainComplex A ℤ}

variable (k : Type u) [Field k] [Linear k A]
open Simplicial SimplicialCategory CoherentNerve
variable (f : F ⟶ G) [HasHomotopyCofiber f] [HasHomotopyCofiber (mappingCone.inr f)]
local notation "g" => mappingCone.inr f
local notation "P" => FiberCone.obj (mappingCone.inr f)
open scoped ZeroObject
open CoherentNerve.Span CoherentNerve.Reflection
open FiberCone.Cospan.Terminal
variable [HasZeroObject (CochainComplex A ℤ)]

section
variable {S : SSet.{u}} {x y : S _⦋1⦌}

private theorem lastEdge (a : S _⦋3⦌) :
    (reverse S).map (Span.base 1).op a = S.δ 0 (S.δ 0 a) := by
  have h : turn (Span.base 1) = SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ 0 := by
    ext i : 3; fin_cases i <;> rfl
  change S.map (turn (Span.base 1)).op a = _
  rw [h,op_comp,FunctorToTypes.map_comp_apply]
  rfl

private theorem middle (a : S _⦋3⦌) : (reverse S).map (seam 1).op a = S.δ 2 a := by
  have h : turn (seam 1) = SimplexCategory.δ 2 := by ext i : 3; fin_cases i <;> rfl
  change S.map (turn (seam 1)).op a = _
  rw [h]
  rfl

theorem source_edge (a : (over x y) _⦋1⦌) :
    (Reflection.source x y).app (op ⦋1⦌) a = S.δ 2 (S.δ 3 a.left) := by
  have h : turn (tailBlock 1) = SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ 3 := by
    ext i : 3; fin_cases i <;> rfl
  change S.map (turn (tailBlock 1)).op a.left = _
  rw [h,op_comp,FunctorToTypes.map_comp_apply]
  rfl

theorem over_faces (a : (over x y) _⦋1⦌) (i : Fin 2) :
    ((over x y).δ i a).left = S.δ (i.castSucc.castSucc) a.left ∧
    ((over x y).δ i a).right = S.δ (i.castSucc.castSucc) a.right := by
  have h : turn (Span.shift (Span.shift (turn (SimplexCategory.δ i)))) =
      SimplexCategory.δ i.castSucc.castSucc := by
    ext j : 3; fin_cases i <;> fin_cases j <;> rfl
  let θ := turn (Span.shift (Span.shift (turn (SimplexCategory.δ i))))
  change S.map θ.op a.left = _ ∧ S.map θ.op a.right = _
  unfold θ
  rw [h]
  exact ⟨rfl,rfl⟩
end

def zeroRotation : (mappingNerve (A := A) k) _⦋3⦌ :=
  letI := mappingSimplicialCategory (A := A) k
  let a : P ⟶ (0 : CochainComplex A ℤ) := 0
  let b : (0 : CochainComplex A ℤ) ⟶ mappingCone f := 0
  (diagram (comparison f) a b (constant (a ≫ b)) (constant_face _ 0)).tetrahedron

theorem zeroRotation_faces :
    letI := mappingSimplicialCategory (A := A) k
    let S := mappingNerve (A := A) k
    S.δ 0 (zeroRotation k f) = Cospan.zeroTriangle k g ∧
    S.δ 1 (zeroRotation k f) = ConeTrack.zeroTriangle k f ∧
    S.δ 2 (zeroRotation k f) = triangle (comparison f) (0 : P ⟶ mappingCone f) ∧
    S.δ 3 (zeroRotation k f) = triangle (comparison f) (0 : P ⟶ (0 : CochainComplex A ℤ)) := by
  letI := mappingSimplicialCategory (A := A) k
  let a : P ⟶ (0 : CochainComplex A ℤ) := 0
  let b : (0 : CochainComplex A ℤ) ⟶ mappingCone f := 0
  have h : Three.pre (comparison f) (constant (a ≫ b)) =
      constant ((0 : F ⟶ (0 : CochainComplex A ℤ)) ≫ b) := by
    rw [constant_pre,← Category.assoc,show comparison f ≫ a = 0 from comp_zero]
  have w := whisker_faces (comparison f) a b _ (constant_face (a ≫ b) 0)
    _ (constant_face _ 1) _ (show comparison f ≫ a = 0 from comp_zero) _ h (constant_face _ 0)
  exact ⟨w.1.trans (strict_triangle a b),w.2.1.trans (strict_triangle _ b),
    w.2.2.1.trans (congrArg (triangle (comparison f)) (show a ≫ b = 0 from comp_zero)),w.2.2.2⟩

def overEdge : (full k g) _⦋1⦌ := by
  letI := mappingSimplicialCategory (A := A) k
  refine ⟨rotation k f,zeroRotation k f,?_,?_,?_⟩
  · refine (lastEdge (rotation k f)).trans ?_
    rw [(rotation_faces k f).1]
    exact (fiberTriangle_faces g k).2.1
  · refine (lastEdge (zeroRotation k f)).trans ?_
    rw [(zeroRotation_faces k f).1]
    exact (Cospan.zeroTriangle_faces k g).2.1
  refine (middle (rotation k f)).trans (Eq.trans ?_ (middle (zeroRotation k f)).symm)
  rw [(rotation_faces k f).2.2.1,(zeroRotation_faces k f).2.2.1]

theorem overEdge_source :
    letI := mappingSimplicialCategory (A := A) k
    (Cospan.Terminal.source k g).app (op ⦋1⦌) (overEdge k f) = edge (comparison f) := by
  letI := mappingSimplicialCategory (A := A) k
  refine (source_edge (overEdge k f)).trans ?_
  change (mappingNerve k).δ 2 ((mappingNerve k).δ 3 (rotation k f)) = _
  rw [(rotation_faces k f).2.2.2]
  exact (triangle_faces _ _).1

theorem overEdge_end :
    (full k g).δ 0 (overEdge k f) = fiberVertex k g := by
  letI := mappingSimplicialCategory (A := A) k
  have h := over_faces (overEdge k f) 0
  exact Under.Joined.ext (h.1.trans (rotation_faces k f).1) (h.2.trans (zeroRotation_faces k f).1)

/-- The starting pair is literally the two faces of the initial cocone. -/
theorem overEdge_start :
    ((full k g).δ 1 (overEdge k f)).left = (ConeTrack.coneCocone k f).left ∧
    ((full k g).δ 1 (overEdge k f)).right = (ConeTrack.coneCocone k f).right := by
  letI := mappingSimplicialCategory (A := A) k
  have h := over_faces (overEdge k f) 1
  exact ⟨h.1.trans (rotation_faces k f).2.1,h.2.trans (zeroRotation_faces k f).2.1⟩

/-- The comparison in the full cone category and its image in the
original nerve. The isomorphism assertion concerns that image. -/
theorem rotation_compatibility :
    letI := mappingSimplicialCategory (A := A) k
    let e := overEdge k f
    let d := (full k g).δ 1 e
    Under.RightInitial (X := ConeTrack.spanUnder k f) (ConeTrack.coneCocone k f) ∧
    d.left = (ConeTrack.coneCocone k f).left ∧
    d.right = (ConeTrack.coneCocone k f).right ∧
    (full k g).δ 0 e = fiberVertex k g ∧
    Under.RightInitial (X := reverse (full k g)) (fiberVertex k g) ∧
    (Cospan.Terminal.source k g).app (op ⦋1⦌) e = edge (comparison f) ∧
    IsIso (gen (comparison f)) ∧ comparison f ≫ π g = f ∧
    Three.pre (comparison f) (trianglePath (C := CochainComplex A ℤ) (fiberTriangle g k)) =
      trianglePath (C := CochainComplex A ℤ) (ConeTrack.coneTriangle k f) := by
  letI := mappingSimplicialCategory (A := A) k
  exact ⟨ConeTrack.cone_initial k f,(overEdge_start k f).1,(overEdge_start k f).2,
    overEdge_end k f,(fiber_terminal k g).2,overEdge_source k f,comparison_iso k f,
    comparison_π f,pre_trianglePath k f⟩

end GLCFoundations.ConeRotation
