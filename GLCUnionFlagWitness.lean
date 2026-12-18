import GLCUnionFlagStamp
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Resolution

variable {J : Type u} {k : Type u} [Field k] {F : J → Ch k} {A : Ch k}
variable {n m : ℕ} {t r : SimplexCategoryᵒᵖ} {i j : V.{u} n}
variable {X : SSet.{u}} {Y Z W : Kan.{u}}
open Bridge (atPt Cell onTail tail_pad bumped peak peak_unit Port frontPt zero drop single)
open CoherentNerve.Span (same_val direct)
variable {b d : Data (stages F A) 0}

open CoherentNerve.Span (stem_unique stem bit)
open FieldStages.Weights.Telescope (start finish)
open Bridge (ins ins_start ins_finish ins_join ins_push erase erase_ins recover bit_ins separate)

open CoherentNerve.Span.Under (pathFiber baseMap pathMap pairPath pairPath_base pairPath_run path_ext)
open EndpointPath (run run_pre run_eval)
open Bridge (Chart)
variable {P Q : SSet.{u}}

theorem flat_values {p : ℕ} (b : Data (stages F A) 0) (h : Flat (view b))
    (d : Word J p) (i : V.{u} p) (x : (FiniteSupport.atStage F A (d.obj i.down)).obj t)
    (u v : (Right.leg i).obj t) :
    (Spaces.eval _ (apex b).val).app t (feed F A d i x u,track b t) =
    (Spaces.eval _ (apex b).val).app t (feed F A d i x v,track b t) := by
  unfold track row rows
  rw [collect_at,collect_at,h (first 0) d u v]

def step (j : J) : Word J 1 :=
  ComposableArrows.mk₁ (homOfLE (show (∅ : Finset J) ≤ {j} from bot_le))

theorem detects (l : J) : testAt l (step l) = 𝟙 _ := by
  ext i : 3
  fin_cases i
  · change (if l ∈ (∅ : Finset J) then (1 : Fin 2) else 0) = 0
    simp
  change (if l ∈ ({l} : Finset J) then (1 : Fin 2) else 0) = 1
  exact if_pos (Finset.mem_singleton_self _)

abbrev rising := Right.stairs.{u} 1
abbrev still : (Right.leg (first.{u} 1)) _⦋1⦌ :=
  (Right.leg (first 1)).map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0).op rising

theorem rises (j : J) (x : (FiniteSupport.atStage F A ∅) _⦋1⦌) :
    (stamp j F A).app _ (feed F A (step j) (first 1) x rising) = ULift.up (𝟙 ⦋1⦌) := by
  change ULift.up (Right.cut (Right.stairs.{u} 1) ≫ testAt j (step j)) = _
  rw [Right.cut_stairs,detects,Category.id_comp]

theorem rests (j : J) (x : (FiniteSupport.atStage F A ∅) _⦋1⦌) :
    (stamp j F A).app _ (feed F A (step j) (first 1) x still) = Span.clock (op ⦋1⦌) 0 := by
  change ULift.up (Right.cut still.{u} ≫ testAt j (step j)) = _
  have e : Right.cut still.{u} = SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 ≫ Right.cut rising.{u} := rfl
  rw [e,detects,rising,Right.cut_stairs,Category.comp_id,Category.comp_id]
  rfl

end Resolution
end GLCFoundations.Spaces.Subsets
