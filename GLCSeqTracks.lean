import GLCSeqTriangles
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Coherent
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly SimplicialCategory CoherentNerve.Corner
open Ordinal (interval adjacent_index)
variable {k : Type u} [Field k] (D : naturals ⟶ ambient k) {a b : ℕ}

theorem src (h : a ≤ b) : (cell D h).obj (pt (first 2)) = obj D a :=
  congrArg (fun e => e.obj (edgePoint 0)) (front_edge D h)
theorem mid (h : a ≤ b) : (cell D h).obj (pt (Span.mid 0)) = obj D b :=
  congrArg (fun e => e.obj (edgePoint 1)) (front_edge D h)
theorem dst (h : a ≤ b) : (cell D h).obj (pt (last 2)) = apex D :=
  congrArg (fun e => e.obj (edgePoint 1)) (faces D h).2.1

def path (h : a ≤ b) : (sHom (obj D a) (apex D)) _⦋1⦌ :=
  Right.move (src D h) (dst D h) (trianglePath (cell D h))

theorem path_start (h : a ≤ b) :
    (sHom _ _).δ 1 (path D h) = homEquiv' _ _ (leg D a) := by
  unfold path
  change (sHom _ _).map (SimplexCategory.δ (1 : Fin 2)).op _ = _
  rw [← Right.move_map]
  exact (congrArg (Right.move (src D h) (dst D h)) (trianglePath_src (cell D h))).trans
    (Ordinal.edge_value _ _ (faces D h).2.1 _ _)

theorem path_end (h : a ≤ b) :
    (sHom _ _).δ 0 (path D h) = homEquiv' _ _ (arrowAt D h ≫ leg D b) := by
  unfold path
  change (sHom _ _).map (SimplexCategory.δ (0 : Fin 2)).op _ = _
  rw [← Right.move_map]
  refine (congrArg (Right.move (src D h) (dst D h)) (trianglePath_tgt (cell D h))).trans ?_
  exact Ordinal.move_edge_comp (src D h) (mid D h) (dst D h)
    (Ordinal.edge_value _ _ (front_edge D h) _ _) (Ordinal.edge_value _ _ (faces D h).2.2 _ _)

theorem path_adjacent (j : ℕ) :
    path D (Nat.le_add_right j 1) = actualTrack (stepMap D) j := by
  let h := Nat.le_add_right j 1
  let f := stepMap D
  have e := (adjacent D j).trans (Ordinal.on_adjacent f j).symm
  exact (Span.same_val (x := first 2) (y := last 2) e (src D h) (dst D h)
    (Ordinal.src f h) (Ordinal.dst f h) intervalFlag).trans (Ordinal.path_adjacent f j)

theorem signed_track (j : ℕ) :
    (simplexRead k (obj D j) (apex D) 1).hom (path D (Nat.le_add_right j 1)) =
      - ((CochainComplex.HomComplex.Cochain.ofHom (inc (obj D) j)).comp
          (CochainComplex.mappingCone.inl (diff (stepMap D))) (zero_add _)) := by
  rw [path_adjacent]
  exact normalized (stepMap D) j

/-- A telescope colimit for every diagram on the full ordinal nerve.
The prescribed restriction includes the signed triangles, simultaneously
for all consecutive arrows. -/
theorem sequential :
    IsColimitVertex D (chosen D) ∧
    (chosen D).tip = Right.point (telescope (stepMap D)) ∧
    (forget D).app _ (chosen D) = cocone (stepMap D) ∧
    (∀ j, actualLeg D j = edge (legMap (stepMap D) j) ∧
      path D (Nat.le_add_right j 1) = actualTrack (stepMap D) j) ∧
    ∀ (a b : ℕ) (h : a ≤ b),
      (sHom _ _).δ 1 (path D h) = homEquiv' _ _ (leg D a) ∧
      (sHom _ _).δ 0 (path D h) = homEquiv' _ _ (arrowAt D h ≫ leg D b) :=
  ⟨universal D,tip_eq D,chosen_restrict D,fun j => ⟨leg_eq D j,path_adjacent D j⟩,
    fun _ _ h => ⟨path_start D h,path_end D h⟩⟩

end GLCFoundations.FieldStages.Weights.Telescope.Coherent
