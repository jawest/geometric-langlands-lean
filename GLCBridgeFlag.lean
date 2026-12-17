import GLCBridgeSteps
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
open FieldStages.Weights
open FieldStages.Weights.Telescope
open Straight (original imageTracks)
open SimplicialModule
variable {k : Type u} [Field k] (A : Ch k) (D : naturals ⟶ ambient k)
theorem ins_flag : ins (i := first 0) (direct (op ⦋1⦌)) (ULift.up (𝟙 ⦋1⦌)) = intervalFlag.{u} := by
  apply ins_ext
  · intro l
    rw [ins_mid]
    change l = 1 ↔ ULift.up (1 : Fin 3) ∈ (intervalFlag.obj l).I
    rw [intervalFlag_mem]
    simp
  intro l x
  have h : x = first 0 := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
  subst x
  exact iff_of_true (SimplicialThickening.Path.right _) (SimplicialThickening.Path.right _)


theorem read_flag {F : ℕ → Kan.{u}} {f : ∀ j, F j ⟶ F (j+1)}
    (b : Data f 0) (l : ℕ) (v : nerve.{u} _⦋2⦌)
    (e : (Bridge.extract b l).val = v) (p : Bridge.apex b = X)
    (h : v.obj (pt (first 2)) = F l) (q : v.obj (pt (last 2)) = X) :
    Right.move rfl p ((track b l).app (op ⦋1⦌) (ULift.up (𝟙 ⦋1⦌))) =
    Right.move h q (trianglePath v) := by
  let w := Bridge.extract b l
  have g := Span.same_val (x := first 2) (y := last 2) e
    w.row.base ((w.col.node (first 0)).trans p) h q intervalFlag
  change Right.move rfl p ((w.film.run (first 0)).app (op ⦋1⦌)
    (ins (i := first 0) (direct _) (ULift.up (𝟙 ⦋1⦌)))) = _
  rw [ins_flag]
  refine Eq.trans ?_ g
  have same {B C E L : Kan.{u}} (l : B = C) (r : E = L) (j : L = Bridge.apex b)
      (z : (sHom B E) _⦋1⦌) :
      Right.move rfl p (Right.move rfl j (Right.move l r z)) =
      Right.move l (r.trans (j.trans p)) z := by
    subst B E L
    rfl
  exact same w.row.base (w.row.node (bump (first 0))) (w.col.node (first 0))
    ((w.val.map _ _).app (op ⦋1⦌) intervalFlag)
end GLCFoundations.Spaces.Bridge
