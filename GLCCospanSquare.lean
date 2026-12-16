import GLCCospanEndpoint

/-! # The signed fiber triangle and the zero triangle as a fixed-source cone -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FiberCone.Cospan
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open SimplicialModule PathExtension EndpointPath
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G Z : CochainComplex A ℤ} (f : F ⟶ G)
  {n m : ℕ} {i j : V.{u} n}


open scoped ZeroObject
open Reflection (mirror)
variable [HasHomotopyCofiber f] [HasZeroObject (CochainComplex A ℤ)]

def zeroTriangle : (mappingNerve (A := A) k) _⦋2⦌ :=
  letI := mappingSimplicialCategory (A := A) k
  triangle (0 : obj f ⟶ (0 : CochainComplex A ℤ)) (0 : (0 : CochainComplex A ℤ) ⟶ G)

theorem zeroTriangle_faces :
    letI := mappingSimplicialCategory (A := A) k
    (mappingNerve k).δ 2 (zeroTriangle k f) = edge (0 : obj f ⟶ (0 : CochainComplex A ℤ)) ∧
    (mappingNerve k).δ 0 (zeroTriangle k f) = edge (0 : (0 : CochainComplex A ℤ) ⟶ G) ∧
    (mappingNerve k).δ 1 (zeroTriangle k f) = edge (0 : obj f ⟶ G) := by
  letI := mappingSimplicialCategory (A := A) k
  have h := triangle_faces (0 : obj f ⟶ (0 : CochainComplex A ℤ))
    (0 : (0 : CochainComplex A ℤ) ⟶ G)
  rw [zero_comp] at h
  exact h

theorem diagonal : (mappingNerve k).δ 1 (fiberTriangle f k) =
    (mappingNerve k).δ 1 (zeroTriangle k f) :=
  (fiberTriangle_faces f k).2.2.trans (zeroTriangle_faces k f).2.2.symm

def square : Δ[1] ⊗ Δ[1] ⟶ mappingNerve (A := A) k :=
  ConeTrack.glue _ _ (diagonal k f)

def squarePoint : (fixed k (obj f) f 0) _⦋0⦌ := by
  letI := mappingSimplicialCategory (A := A) k
  have hb : turn (Span.base 0) = SimplexCategory.δ 0 := by ext x : 3; fin_cases x <;> rfl
  have hs : turn (seam 0) = SimplexCategory.δ 1 := by ext x : 3; fin_cases x <;> rfl
  refine ⟨⟨fiberTriangle f k,?_,?_⟩,⟨zeroTriangle k f,?_,?_⟩,?_⟩
  · change (mappingNerve k).map (turn (Span.base 0)).op (fiberTriangle f k) = _
    rw [hb]
    exact (fiberTriangle_faces f k).2.1
  · exact (simplicialNerveVertices (C := CochainComplex A ℤ)).injective rfl
  · change (mappingNerve k).map (turn (Span.base 0)).op (zeroTriangle k f) = _
    rw [hb]
    exact (zeroTriangle_faces k f).2.1
  · exact (simplicialNerveVertices (C := CochainComplex A ℤ)).injective rfl
  change (mappingNerve k).map (turn (seam 0)).op (fiberTriangle f k) =
    (mappingNerve k).map (turn (seam 0)).op (zeroTriangle k f)
  rw [hs]
  exact diagonal k f

theorem squarePoint_faces :
    (squarePoint k f).left.val = (square k f).app (op ⦋2⦌) ConeTrack.lower ∧
    (squarePoint k f).right.val = (square k f).app (op ⦋2⦌) ConeTrack.upper :=
  ⟨(ConeTrack.glue_triangles _ _ (diagonal k f)).1.symm,
    (ConeTrack.glue_triangles _ _ (diagonal k f)).2.symm⟩

def reflected := (reflect k (obj f) f 0).hom.app (op ⦋0⦌) (squarePoint k f)

private theorem shortRoute (t : SimplexCategoryᵒᵖ) :
    mirror (route (i := first.{u} 0) 1 (direct t) (clock t 0)) =
      ((SimplicialThickening.functor (act (SimplexCategory.δ (2 : Fin 3)))).map
        (pt (first 1)) (pt (last 1))).app t (direct t) := by
  apply flags_ext
  intro r
  ext x
  change (∃ y : V.{u} 2, y ∈ ((route (i := first 0) 1 (direct t) (clock t 0)).obj r).I ∧
    Span.flip y = x) ↔ ∃ y : V.{u} 1, y ∈ Set.univ ∧ act (SimplexCategory.δ (2 : Fin 3)) y = x
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [route_mem] at hy
    rcases hy with rfl|⟨e,_⟩|⟨⟨i⟩,_,rfl⟩
    · exact ⟨last 1,Set.mem_univ _,rfl⟩
    · exact (Fin.zero_ne_one e).elim
    fin_cases i
    exact ⟨first 1,Set.mem_univ _,rfl⟩
  rintro ⟨⟨y⟩,_,rfl⟩
  fin_cases y
  · exact ⟨_,((route (i := first 0) 1 (direct t) (clock t 0)).obj r).right,rfl⟩
  exact ⟨_,((route (i := first 0) 1 (direct t) (clock t 0)).obj r).left,rfl⟩

private theorem longRoute (t : SimplexCategoryᵒᵖ) (b : I.{u}.obj t) :
    mirror (route (i := first 0) 0 (direct t) b) =
      (paths (src 0) (tag (first 0))).map b.down.op intervalFlag := by
  apply flags_ext
  intro r
  ext x
  obtain ⟨x⟩ := x
  change (∃ y : V.{u} 2, y ∈ ((route (i := first 0) 0 (direct t) b).obj r).I ∧
    Span.flip y = ULift.up x) ↔ ULift.up x ∈ (intervalFlag.{u}.obj (b.down.toOrderHom r)).I
  rw [intervalFlag_mem]
  constructor
  · rintro ⟨y,hy,e⟩
    rw [route_mem] at hy
    rcases hy with rfl|⟨h,rfl⟩|⟨⟨i⟩,_,rfl⟩
    · exact .inr (.inl (congrArg ULift.down e.symm))
    · exact .inr (.inr ⟨congrArg ULift.down e.symm,h⟩)
    fin_cases i
    exact .inl (congrArg ULift.down e.symm)
  rintro (rfl|rfl|⟨rfl,h⟩)
  · exact ⟨_,((route (i := first 0) 0 (direct t) b).obj r).right,rfl⟩
  · exact ⟨_,((route (i := first 0) 0 (direct t) b).obj r).left,rfl⟩
  exact ⟨mid 0,(route_mem ..).mpr (.inr (.inl ⟨h,rfl⟩)),rfl⟩

variable (t : SimplexCategoryᵒᵖ)

theorem square_arm :
    letI := mappingSimplicialCategory (A := A) k
    (arm (reflected k f).left (first 0)).app t (direct t) =
      (mappingUnitEquiv k _ _ (π f)).app t PUnit.unit := by
  letI := mappingSimplicialCategory (A := A) k
  change ((fiberTriangle f k).map _ _).app t
    (mirror (route (i := first 0) 1 (direct t) (clock t 0))) = _
  rw [shortRoute]
  exact same_val (x := first 1) (y := last 1) (fiberTriangle_faces f k).1
    rfl rfl rfl rfl (direct t)

theorem square_track (b : I.{u}.obj t) :
    letI := mappingSimplicialCategory (A := A) k
    (Span.track (reflected k f).left (first 0)).app t (direct t,b) =
      (underlying (mappingModule k (obj f) G)).map b.down.op (fiberPath f k) := by
  letI := mappingSimplicialCategory (A := A) k
  change ((fiberTriangle f k).map _ _).app t (mirror (route (i := first 0) 0 (direct t) b)) = _
  rw [longRoute]
  refine Eq.trans ?_ (congrArg ((sHom (obj f) G).map b.down.op) (fiberTriangle_path f k))
  exact congrFun (((fiberTriangle f k).map (pt (src 0)) (pt (tag (first 0)))).naturality
    b.down.op) intervalFlag

end GLCFoundations.FiberCone.Cospan
