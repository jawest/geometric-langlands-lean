import GLCOrdIntervals

/-! Read each actual triangle path after identifying its endpoints.
On adjacent vertices this gives the original signed telescope track. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Ordinal
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly Cocones.Lifting
open SimplicialModule.Boundary
variable {n m l : ℕ} {s t : SimplexCategoryᵒᵖ} {S K E : SSet.{u}}
variable {d : K ⟶ S} {i : Fin (n+3)}
open SimplicialCategory CoherentNerve.Corner
variable {k : Type u} [Field k] {F : ℕ → Ch k} (f : ∀ j, F j ⟶ F (j+1))
variable {a b : ℕ}

variable {X Y Z : Ch k}

theorem edge_value (e : (ambient k) _⦋1⦌) (g : X ⟶ Y) (h : e = edge g)
    (l : e.obj (edgePoint 0) = X) (r : e.obj (edgePoint 1) = Y) :
    Right.move l r (homEquiv' _ _ (CoherentNerve.arrow e)) = homEquiv' _ _ g := by
  subst e
  rw [arrow_edge]
  rfl

theorem edge_comp (u : X ⟶ Y) (v : Y ⟶ Z) :
    homEquiv' _ _ (u ≫ v) = (sHomComp X Y Z).app (op ⦋0⦌)
      (homEquiv' _ _ u,homEquiv' _ _ v) := by
  unfold homEquiv'
  rw [Equiv.trans_apply,eHomEquiv_comp]
  rfl

theorem move_edge_comp {U V W : Ch k} (l : U = X) (m : V = Y) (r : W = Z)
    {g : U ⟶ V} {d : V ⟶ W} {u : X ⟶ Y} {v : Y ⟶ Z}
    (p : Right.move l m (homEquiv' _ _ g) = homEquiv' _ _ u)
    (q : Right.move m r (homEquiv' _ _ d) = homEquiv' _ _ v) :
    Right.move l r (homEquiv' _ _ (g ≫ d)) = homEquiv' _ _ (u ≫ v) := by
  rw [edge_comp,Right.move_comp _ m,p,q,edge_comp]

theorem src (h : a ≤ b) : (triangle f h).obj (pt (first 2)) = F a :=
  congrArg (fun e => e.obj (edgePoint 0)) (front_edge f h)
theorem mid (h : a ≤ b) : (triangle f h).obj (pt (Span.mid 0)) = F b :=
  congrArg (fun e => e.obj (edgePoint 1)) (front_edge f h)
theorem dst (h : a ≤ b) : (triangle f h).obj (pt (last 2)) = telescope f :=
  congrArg (fun e => e.obj (edgePoint 1)) (left_leg f h)

/-- Read the actual interval flag, including on composite arrows. -/
def path (h : a ≤ b) : (sHom (F a) (telescope f)) _⦋1⦌ :=
  Right.move (src f h) (dst f h) (trianglePath (triangle f h))

theorem path_start (h : a ≤ b) :
    (sHom _ _).δ 1 (path f h) = homEquiv' _ _ (legMap f a) := by
  unfold path
  change (sHom _ _).map (SimplexCategory.δ (1 : Fin 2)).op _ = _
  rw [← Right.move_map]
  exact (congrArg (Right.move (src f h) (dst f h)) (trianglePath_src (triangle f h))).trans
    (edge_value _ _ (left_leg f h) _ _)

theorem path_end (h : a ≤ b) :
    (sHom _ _).δ 0 (path f h) = homEquiv' _ _ (chain f h ≫ legMap f b) := by
  unfold path
  change (sHom _ _).map (SimplexCategory.δ (0 : Fin 2)).op _ = _
  rw [← Right.move_map]
  refine (congrArg (Right.move (src f h) (dst f h)) (trianglePath_tgt (triangle f h))).trans ?_
  exact move_edge_comp (src f h) (mid f h) (dst f h)
    (edge_value _ _ (front_edge f h) _ _) (edge_value _ _ (right_leg f h) _ _)

theorem path_adjacent (j : ℕ) : path f (Nat.le_add_right j 1) = actualTrack f j := by
  let v := extract (cocone f) j
  have e := Span.same_val (x := first 2) (y := last 2)
    (on_adjacent f j) (src f _) (dst f _) v.row.base
    ((v.row.node _).trans (v.col.node (first 0))) intervalFlag
  exact e.trans (move_twice v.row.base (v.row.node _) (v.col.node (first 0))
    (trianglePath v.val)).symm

end GLCFoundations.FieldStages.Weights.Telescope.Ordinal
