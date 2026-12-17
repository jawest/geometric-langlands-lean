import GLCBridgeVertex

/-! Transfer the flag contraction to right maps. The comparison extends the explicit vertex bijection using boundary lifting. The extension in higher degrees depends on choices. -/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Bridge
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights (relabel)
open CoherentNerve.Span
open FieldStages.Weights.Sums (link casesHead)
open FieldStages.Weights.Telescope (spine generator meeting assemble assemble_gen spine_ext back_one both_left both_right upPath start finish)
open EndpointPath (I)
variable {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Kan.{u}} {i j : V.{u} n} {a : nerve.{u} _⦋n⦌}
variable {F : ℕ → Kan.{u}} {f : ∀ j, F j ⟶ F (j+1)}
variable {b d : Data f 0}
open Cocones.Assembly (Covers point_zero under_quasi)
open FieldStages.Weights.Transport (right_out covers_out initial_of_left)

abbrev Maps (b d : Data f 0) := Right.space (S := under (sequence f)) b d

def asLeft (z : (Maps b d) _⦋0⦌) : (Out b d) _⦋0⦌ := by
  refine ⟨⟨z.val,?_⟩,?_⟩
  · exact ((congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => (under (sequence f)).map θ.op z.val)
      (show frontPt 0 = Right.initial 0 from by ext i : 3; fin_cases i; rfl)).trans z.property.1).trans (point_zero (X := under (sequence f)) b)
  exact (Cocones.Assembly.target_zero z).trans (point_zero (X := under (sequence f)) d).symm

def asRight (z : (Out b d) _⦋0⦌) : (Maps b d) _⦋0⦌ := by
  refine ⟨z.val.val,?_,?_⟩
  · erw [show Right.initial 0 = frontPt 0 from by ext i : 3; fin_cases i; rfl]
    exact (Out.front z).trans (point_zero (X := under (sequence f)) b).symm
  erw [show Right.tip 0 = drop 0 from by ext i : 3; fin_cases i; rfl]
  exact (Out.tail z).trans (point_zero (X := under (sequence f)) d)

/-- Every edge in the full cocone category gives a point of the endpoint
fiber by reading its apex and the squares over all adjacent edges. -/
def vertex (b d : Data f 0) : (Maps b d) _⦋0⦌ ≃ (large (Fiber b d)) _⦋0⦌ where
  toFun z := ULift.up (((charts b d 0 (asLeft z)).val (first 0)).app (op ⦋0⦌) (direct _))
  invFun y := asRight ((charts b d 0).symm ⟨fun _ => Under.fixed y.down _,fun _ _ => rfl⟩)
  left_inv z := by
    let c := charts b d 0 (asLeft z)
    suffices h : (⟨fun _ => Under.fixed ((c.val (first 0)).app (op ⦋0⦌) (direct _)) _,
        fun _ _ => rfl⟩ : Chart (Fiber b d) 0) = c by
      exact congrArg asRight ((congrArg (charts b d 0).symm h).trans
        ((charts b d 0).symm_apply_apply _))
    apply Chart.ext
    funext i
    have hi : i = first 0 := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
    subst i
    apply NatTrans.ext
    funext t p
    refine Eq.trans (congrFun ((c.val (first 0)).naturality (zero t.unop.len).op) (direct _)).symm ?_
    exact congrArg ((c.val (first 0)).app t) ((single _).trans (single p).symm)
  right_inv y := by
    let c : Chart (Fiber b d) 0 := ⟨fun _ => Under.fixed y.down _,fun _ _ => rfl⟩
    change ULift.up (((charts b d 0 ((charts b d 0).symm c)).val (first 0)).app (op ⦋0⦌)
      (direct _)) = y
    rw [Equiv.apply_symm_apply]
    exact congrArg ULift.up (point_zero y.down)

def Universal (b : Data f 0) := ∀ Y : Kan.{u}, Straight.EquivMap (image b Y)

theorem family_kan (f : ∀ j, F j ⟶ F (j+1)) (Y : Kan.{u}) :
    SSet.KanComplex (Fam f Y) :=
  Straight.space_kan (Z := fun l => sHom (F l) Y) _ (fun _ => locally_kan _ _)

theorem fiber_contract (h : Universal b) (d : Data f 0) : Reflection.contracts (Fiber b d) := by
  letI := family_kan f (apex d)
  letI := locally_kan (apex b) (apex d)
  exact Factor.contracts _ _ (h (apex d))

theorem initiality (h : Universal b) : IsColimitVertex (sequence f) b := by
  letI := Spaces.quasicategory.{u}
  letI := under_quasi (sequence f)
  exact initial_of_left (fun d => shrinks (fiber_contract h d))


theorem right_fiber (h : Universal b) (d : Data f 0) :
    ∃ (u : Maps b d ⟶ large (Fiber b d)) (v : large (Fiber b d) ⟶ Maps b d),
      (∀ z, u.app (op ⦋0⦌) z = vertex b d z) ∧
      (∀ y, v.app (op ⦋0⦌) y = (vertex b d).symm y) ∧
      Straight.Hom (𝟙 _) (u ≫ v) ∧ Straight.Hom (𝟙 _) (v ≫ u) := by
  letI := Spaces.quasicategory.{u}
  letI := under_quasi (sequence f)
  have hc : Extensible (Maps b d) := (right_out
    (covers_out (x := (show (under (sequence f)) _⦋0⦌ from b))
      (fun y => shrinks (fiber_contract h y))) d).extends_at _
  have hs : Extensible (large (Fiber b d)) := by
    letI := family_kan f (apex d)
    letI := locally_kan (apex b) (apex d)
    letI := fiber_kan (image b (apex d)) (target d)
    letI := large_kan (X := Fiber b d)
    intro M
    exact extensible (large_contract (fiber_contract h d))
  obtain ⟨u,hu⟩ := extend_vertices (P := Maps b d) hs (vertex b d)
  obtain ⟨v,hv⟩ := extend_vertices (P := large (Fiber b d)) hc (vertex b d).symm
  exact ⟨u,v,hu,hv,any_hom hc _ _,any_hom hs _ _⟩

end GLCFoundations.Spaces.Bridge
