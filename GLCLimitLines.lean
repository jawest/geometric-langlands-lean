import GLCLimitSplit
import GLCMappingSimplicialTests
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Compact
open scoped Classical
open CochainComplex CoherentNerve
variable {k : Type u} [Field k] {F : ℕ → Ch k} (f : ∀ j, F j ⟶ F (j+1))
local notation "K" => HomotopyCategory (Mod k) (ComplexShape.up ℤ)
local notation "Q" => HomotopyCategory.quotient (Mod k) (ComplexShape.up ℤ)
variable {X : HomotopyCategory (Mod k) (ComplexShape.up ℤ)}
variable {A B U V W : Ch k} (n : ℕ)
namespace Example
open HomologicalComplex PerfectNerve

abbrev source := unitComplex ℚ
abbrev L := singleAt (ModuleCat.of ℚ ℚ) (-1)
abbrev generator : mappingHomology ℚ 1 source L := normalizedFieldMappingClass ℚ

theorem line_good (j : ℤ) : Good (singleAt (ModuleCat.of ℚ ℚ) j) := by
  apply boundedFiniteFieldCohomology
  have off (i : ℤ) (h : i ≠ j) : IsZero ((singleAt (ModuleCat.of ℚ ℚ) j).X i) :=
    isZero_single_obj_X _ j (ModuleCat.of ℚ ℚ) i h
  refine ⟨fun i => ?_,j,j,fun i h => off i (by omega)⟩
  by_cases e : i = j
  · subst i
    exact FiniteDimensional.of_injective
      (singleObjXSelf (ComplexShape.up ℤ) j (ModuleCat.of ℚ ℚ)).toLinearEquiv.toLinearMap
      (singleObjXSelf (ComplexShape.up ℤ) j (ModuleCat.of ℚ ℚ)).toLinearEquiv.injective
  letI := small (off i e)
  infer_instance

/-- Each step adds one new copy of the rational line in degree −1. -/
def tower : ℕ → Ch ℚ
  | 0 => L
  | i+1 => tower i ⊞ L

def addLine (i : ℕ) : tower i ⟶ tower (i+1) := biprod.inl (Y := L)
def fresh (i : ℕ) : L ⟶ tower (i+1) := biprod.inr (X := tower i)

theorem tower_good (i : ℕ) : Good (tower i) := by
  induction i with
  | zero => exact line_good (-1)
  | succ i ih => exact pair ih (line_good (-1))

abbrev T := telescope addLine

def next (i : ℕ) : mappingHomology ℚ 1 source (tower (i+1)) :=
  (push 1 source (fresh i)).hom generator

def witness (i : ℕ) : mappingHomology ℚ 1 source T :=
  (push 1 source (legMap addLine (i+1))).hom (next i)

theorem detect_leg (i : ℕ) :
    Function.Injective (push 1 source (legMap addLine i)).hom := by
  apply inject_leg addLine 1 (line_good 0) _ i
  intro j
  exact split_injective 1 (addLine j) (biprod.fst (Y := L)) biprod.inl_fst source

theorem outside (i : ℕ) (x : mappingHomology ℚ 1 source (tower i)) :
    (push 1 source (legMap addLine i)).hom x ≠ witness i := by
  intro e
  have t : (push 1 source (addLine i)).hom x = next i := by
    apply detect_leg (i+1)
    have s := over addLine 1 (Nat.le_succ i) source
    rw [show link addLine (Nat.le_succ i) = addLine i from
      Functor.OfSequence.map_le_succ addLine i] at s
    exact (congrArg (fun g => ModuleCat.Hom.hom g x) s).trans e
  let p : tower (i+1) ⟶ L := biprod.snd (X := tower i)
  have h := congrArg (fun z => (push 1 source p).hom z) t
  dsimp only [next] at h
  rw [push_apply,push_apply,show addLine i ≫ p = 0 from biprod.inl_snd,
    show fresh i ≫ p = 𝟙 _ from biprod.inr_snd,push_zero,push_id] at h
  exact normalizedFieldMappingClass_ne_zero ℚ h.symm

end Example

end GLCFoundations.FieldStages.Weights.Telescope.Compact
