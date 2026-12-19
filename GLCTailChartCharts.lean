import GLCTailChartField
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.TailChart
open CoherentNerve CoherentNerve.Cocones Assembly
open Span.Under (RightInitial)
open Cylinder (Witness)
open FilteredField
open ChartColimit
open FiniteSubcomplex
open CategoryTheory.Limits
variable {S X Y K L : SSet.{u+1}} {k : Type u} [Field k]

open scoped LinearPost FieldStages.Weights
open LinearPost
open FieldStages.Weights (Ch ambient)
open FieldStages.Weights.Telescope (both_left both_right)
variable {J F : Type} [Field F] {D : shape (Site J) ⟶ ambient F} (A : Ch F) (z : ConeData D 0)
local notation "U" => LinearPost.nerve F

abbrev view (n : ℕ) := (Cocones.restrict (onShape (stage J n)) (d:=D) rfl).app (op ⦋0⦌) z
abbrev capEdge (n : ℕ) := (chart J).reach (ChartColimit.image A (view z n))
abbrev Choice (n : ℕ) := BranchRect.Steps (BranchRect.input (capEdge A z n))

theorem simultaneous : Nonempty (∀ n, Choice A z n) :=
  ⟨fun _ => Classical.choice (BranchRect.assemble _)⟩

abbrev cell (n : ℕ) : U _⦋2⦌ := ((drop (D ≫ toModules A)).app (op ⦋0⦌) (Spaces.applyCone (toModules A) z)).cells.app _
  (FilteredField.interval (homOfLE (Nat.le_succ n)))

theorem point (n : ℕ) : (onShape (ray J)).app _ (FilteredField.vertex n) =
    (onShape (stage J n)).app _ (FilteredField.vertex (top J)) :=
  ULift.ext _ _ (ComposableArrows.ext₀ rfl)

theorem faces (n : ℕ) :
    (U).δ 1 (cell A z n) = (capEdge A z n).tip ∧
    (U).δ 0 (cell A z n) = (capEdge A z (n+1)).tip := by
  let b := (drop (D ≫ toModules A)).app (op ⦋0⦌) (Spaces.applyCone (toModules A) z)
  let e := FilteredField.interval (homOfLE (Nat.le_succ n))
  have f (i : Fin 2) (m : ℕ) (h : (shape ℕ).δ i e = FilteredField.vertex m) :
      (U).map (both (SimplexCategory.δ i) (𝟙 ⦋0⦌)).op (cell A z n) = (capEdge A z m).tip := by
    refine (congrFun (b.cells.naturality (SimplexCategory.δ i).op) e).symm.trans ?_
    refine (congrArg (b.cells.app _) h).trans ?_
    exact congrArg ((Spaces.applyCone (toModules A) z).cells.app _) (point (J:=J) m)
  have a := f 1 n (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  have b' := f 0 (n+1) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  rw [both_right,CoherentNerve.Span.seam_zero] at a
  rw [both_left] at b'
  exact ⟨a,b'⟩

theorem local_test (n : ℕ) (p : Choice A z n) :
    IsColimitVertex (strictD p ≫ toKan F) (Spaces.applyCone (toKan F) (cone p)) ↔
      Witness Spaces.nerve ((toKan F).app _ ((U).δ 1 (cell A z n))) := by
  letI := Spaces.quasicategory.{0}
  rw [(faces A z n).1,strict_test]
  exact (ChartColimit.cancel (toKan F) p).symm

end GLCFoundations.TailChart
