import GLCSeqTest
import GLCMappingActions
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

/-- Partial geometric series, with exactly r terms starting at i. -/
def series : (r i : ℕ) → F i ⟶ sum F
  | 0, _ => 0
  | r+1, i => inc F i + f i ≫ series r (i+1)

def partialInverse (N : ℕ) : sum F ⟶ sum F :=
  Sigma.desc (f := family F) fun j => series f (N+1-j.down) j.down

theorem partial_on (N i : ℕ) :
    inc F i ≫ partialInverse f N = series f (N+1-i) i := by
  rw [partialInverse,inc,Sums.inj,Sigma.ι_desc]

theorem on_diff (i : ℕ) : inc F i ≫ diff f = inc F i - f i ≫ inc F (i+1) := by
  rw [diff,Preadditive.comp_sub,comp_id,step]

theorem partial_recovers {i N : ℕ} (h : i ≤ N) :
    inc F i ≫ diff f ≫ partialInverse f N = inc F i := by
  rw [← assoc,on_diff,Preadditive.sub_comp,assoc,partial_on,partial_on,
    show N+1-i = (N+1-(i+1))+1 by omega,series,add_sub_cancel_right]

abbrev link {i j : ℕ} (h : i ≤ j) : F i ⟶ F j :=
  (Functor.ofSequence f).map (homOfLE h)

theorem link_step {i j : ℕ} (h : i < j) :
    link f (le_of_lt h) = f i ≫ link f (show i+1 ≤ j from h) :=
  (Functor.OfSequence.map_comp f i (i+1) j (Nat.le_succ i) h).trans
    (congrArg (fun g => g ≫ link f h) (Functor.OfSequence.map_le_succ f i))

def foldTo (N : ℕ) : sum F ⟶ F N :=
  Sigma.desc (f := family F) fun j => if h : j.down ≤ N then link f h else 0

theorem fold_on {i N : ℕ} (h : i ≤ N) : inc F i ≫ foldTo f N = link f h := by
  rw [foldTo,inc,Sums.inj,Sigma.ι_desc]
  exact dif_pos h

theorem fold_diff {i N : ℕ} (h : i < N) :
    inc F i ≫ diff f ≫ foldTo f N = 0 := by
  rw [← assoc,on_diff,Preadditive.sub_comp,assoc,fold_on _ h.le,fold_on _ h,link_step _ h,sub_self]

end GLCFoundations.FieldStages.Weights.Telescope.Compact
