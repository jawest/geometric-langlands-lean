import GLCChartColimitEdge
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ChartColimit
open CoherentNerve CoherentNerve.Cocones Assembly
open Span.Under (RightInitial)
open Cylinder (Witness)
open FilteredField
open Lifting (BeforeLast)
variable {S X Y K L : SSet.{u+1}} {k : Type u} [Field k]

open FieldStages.Weights.Telescope.Idem.Transfer (single pair)

def fold (n : ℕ) : ⦋n+2⦌ ⟶ ⦋n+1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨min i.val (n+1),Nat.lt_succ_of_le (min_le_right _ _)⟩,
    fun i j h => min_le_min (show i.val ≤ j.val from h) (le_refl (n+1))⟩

theorem fold_front (n : ℕ) : Right.initial (n+1) ≫ fold n = 𝟙 _ := by
  ext i : 3
  exact Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))

theorem fold_tip (n : ℕ) : Right.tip (n+1) ≫ fold n = Right.tip n := by
  ext i : 3
  exact Fin.ext (min_eq_right (Nat.le_succ (n+1)))

theorem fold_pair (n : ℕ) :
    pair n ≫ single (n+1) ≫ fold n =
      both (𝟙 ⦋n⦌) (SimplexCategory.σ (0 : Fin 1)) ≫ single n := by
  have u (m : ℕ) (i : Idx (0+m+1)) : (val (single m) i).val = i.val := by
    rcases blocks (p:=m) (n:=0) i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [single,cases_front];rfl
    rw [single,cases_back]
    fin_cases j
    rfl
  ext i : 3
  apply Fin.ext
  change min (val (single (n+1)) (val (pair n) i)).val (n+1) =
    (val (single n) (val (both (𝟙 ⦋n⦌) (SimplexCategory.σ (0 : Fin 1))) i)).val
  rw [u,u]
  rcases blocks (p:=n) (n:=1) i with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [both_front]
    exact min_eq_left (Nat.le_of_lt j.isLt)
  rw [both_back]
  fin_cases j
  · exact min_eq_right (le_refl _)
  exact min_eq_right (Nat.le_succ _)

end GLCFoundations.ChartColimit
