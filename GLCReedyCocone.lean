import GLCReedyFilm
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
open CoherentNerve CochainComplex HomologicalComplex SimplicialModule
open scoped Classical ZeroObject
variable {k : Type u} [Field k] {F : ℕ → Ch k} (f : ∀ i, F i ⟶ F (i+1))
variable {A B C : Ch k} {i j : ℕ}
local notation "Q" => HomotopyCategory.quotient (Mod k) (ComplexShape.up ℤ)
open HomComplex SimplicialCategory MonoidalCategory PathExtension
open Mapping (Space)

variable (A)
abbrev leg (i) := (maps A).map (node F i) ≫ enter f A i

def track (i) : Space A (F i) ⊗ Δ[1] ⟶ underlying (regular f A) :=
  film A (slide f i) ≫ underlyingMap (enter f A (i+1))

theorem step_enter (i) :
    (maps A).map (transition f i) ≫ enter f A (i+1) = enter f A i := by
  have h := colimit.w (spaces (transition f) A) (homOfLE (Nat.le_succ i))
  rw [spaces,Functor.comp_map,Functor.ofSequence_map_homOfLE_succ] at h
  exact h

theorem start_track (i) : endpoint _ 0 ≫ track f A i = underlyingMap (leg f A i) := by
  rw [track,← assoc,film_end A (slide f i) 0 (node F i ≫ transition f i) (slide_start f i)]
  have e : (maps A).map (node F i ≫ transition f i) ≫ enter f A (i+1) = leg f A i := by
    rw [Functor.map_comp,assoc,step_enter]
  exact congrArg underlyingMap e

theorem end_track (i) : endpoint _ 1 ≫ track f A i =
    underlyingMap ((maps A).map (f i)) ≫ underlyingMap (leg f A (i+1)) := by
  rw [track,← assoc,film_end A (slide f i) 1 (f i ≫ node F (i+1)) (slide_end f i),Functor.map_comp]
  rfl

theorem erase_leg (i) : leg f A i ≫ erase f A = colimit.ι (spaces f A) i := by
  rw [leg,assoc,enter_erase,← assoc,← Functor.map_comp,
    show node F i ≫ proj F i = 𝟙 _ from biprod.inr_snd,(maps A).map_id,id_comp]

theorem evaluate_leg (i) : leg f A i ≫ evaluate f A = (maps A).map (legMap f i) := by
  rw [leg,assoc,enter_evaluate,← Functor.map_comp,node_out]

theorem erase_track (i) :
    track f A i ≫ underlyingMap (erase f A) =
      Ordinal.proj _ ≫ underlyingMap (colimit.ι (spaces f A) i) := by
  change film A (slide f i) ≫ underlyingMap (enter f A (i+1) ≫ erase f A) = _
  rw [enter_erase]
  change film _ _ ≫ underlyingMap ((maps A).map (proj F (i+1))) ≫
    underlyingMap (colimit.ι (spaces f A) (i+1)) = _
  rw [← assoc,film_post,slide_proj,film_still,assoc]
  have h := colimit.w (spaces f A) (homOfLE (Nat.le_succ i))
  rw [spaces,Functor.comp_map,Functor.ofSequence_map_homOfLE_succ] at h
  exact congrArg (fun e => Ordinal.proj _ ≫ underlyingMap e) h

variable (D : naturals ⟶ ambient k)
open Coherent (stepMap)
theorem evaluate_track (i) :
    track (stepMap D) A i ≫ underlyingMap (evaluate (stepMap D) A) =
      film A (Coherent.path D (Nat.le_succ i)) := by
  change film A (slide _ i) ≫ underlyingMap (enter _ _ (i+1) ≫ evaluate (stepMap D) A) = _
  rw [enter_evaluate,film_post,slide_path]

end GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
