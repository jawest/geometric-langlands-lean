import GLCWindowGlueTransfer
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.WindowGlue
open scoped Classical
open CoherentNerve CoherentNerve.Cocones FilteredField
open Neighborhood (Window coneCondition)
open Overlap (view seen cut)
open SpaceBridge (Out)
variable {K S X P Y : SSet.{u+1}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

namespace Example
open RayCone.Example (sheet cell)
open Neighborhood.Example (wide cone diagonal labels)

def stripe (j : ℕ) : wide.Subcomplex where
  obj _ x := ∀ i, i ≠ j → x i = x 0
  map θ _ e i h := congrArg (sheet.map θ) (e i h)

theorem stripe_count (j : ℕ) : Countable (Rungs.Core (stripe j : SSet)) := by
  letI := Rungs.cells_count RayCone.Example.countable
  letI each (n : ℕ) : Countable ((stripe j : SSet) _⦋n⦌) := by
    apply Function.Injective.countable (f:=fun x : (stripe j : SSet) _⦋n⦌ =>
      (x.val 0,x.val j))
    intro x y e
    apply Subtype.ext
    funext i
    by_cases h : i = j
    · subst i; exact congrArg Prod.snd e
    exact (x.property i h).trans ((congrArg Prod.fst e).trans (y.property i h).symm)
  unfold Rungs.Core
  infer_instance

def project (j : ℕ) : wide ⟶ (stripe j : SSet) where
  app _ x := ⟨fun i => if i = j then x i else x 0,by
    intro i h
    simp [h]⟩
  naturality _ _ θ := by
    funext x
    apply Subtype.ext
    funext i
    change (if i = j then sheet.map θ (x i) else sheet.map θ (x 0)) =
      sheet.map θ (if i = j then x i else x 0)
    split <;> rfl

theorem retract (j : ℕ) : (stripe j).ι ≫ project j = 𝟙 _ := by
  apply NatTrans.ext
  funext t x
  apply Subtype.ext
  funext i
  change (if i = j then x.val i else x.val 0) = x.val i
  split
  · rfl
  exact (x.property i ‹_›).symm

theorem stripe_quasi (j : ℕ) : SSet.Quasicategory (stripe j : SSet) where
  hornFilling' n i f l r := by
    letI := Neighborhood.Example.quasi
    obtain ⟨g,e⟩ := SSet.Quasicategory.hornFilling l r (f ≫ (stripe j).ι)
    exact ⟨g ≫ project j,by rw [← assoc,← e,assoc,retract,comp_id]⟩

def piece (j : ℕ) : Window wide :=
  ⟨stripe j,stripe_count j,stripe_quasi j,by
    intro M _ g
    have e : (g ≫ (stripe j).ι) ≫ project j = g := by rw [assoc,retract,comp_id]
    have c := (cone (g ≫ (stripe j).ι)).baseCone (project j)
    rw [e] at c
    exact ⟨Rungs.ofJoin c⟩⟩

def common (j : ℕ) : sheet ⟶ ((piece j).val : SSet) :=
  Neighborhood.into diagonal (A:=stripe j) (fun _ _ _ _ => rfl)

theorem separate {j k : ℕ} (a : j ≠ 0) (b : j ≠ k) : ¬ piece j ≤ piece k := by
  let v (i : ℕ) := if i = j then 1 else 0
  have m : labels v ∈ (stripe j).obj (op ⦋2⦌) := by
    intro i e
    change cell (v i + 1) 1 0 = cell (v 0 + 1) 1 0
    rw [show v i = 0 from if_neg e,show v 0 = 0 from if_neg a.symm]
  intro h
  have w : labels v ∈ (stripe k).obj (op ⦋2⦌) :=
    (show stripe j ≤ stripe k from h) _ m
  have e : Neighborhood.Example.read (labels v) j = Neighborhood.Example.read (labels v) 0 :=
    congrArg (fun x : sheet _⦋2⦌ => x.1.down (𝟙 _)) (w j b)
  rw [Neighborhood.Example.recover,Neighborhood.Example.recover,
    show v j = 1 from if_pos rfl,show v 0 = 0 from if_neg a.symm] at e
  contradiction

end Example

end GLCFoundations.WindowGlue
