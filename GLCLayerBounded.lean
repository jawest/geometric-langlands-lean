import GLCLayerSkeleton
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly.Layer
open scoped Classical
variable {J : Type u} {S X Y K : SSet.{u+1}} {A : K.Subcomplex}
  {n m : ℕ} {t s : SimplexCategoryᵒᵖ}
open FieldStages.Weights (ambient)
variable {k : Type u} [Field k]

variable (d : K ⟶ ambient k)

/-- Advance from the (n−1)-skeleton to the n-skeleton using only
a small type of labels for the new nondegenerate simplices. -/
theorem successor (e : J ≃ K.nonDegenerate n)
    (h : HasColimit ((below K n).ι ≫ d)) :
    HasColimit ((below K (n+1)).ι ≫ d) := by
  rw [← layer_eq e]
  exact (layer e).attach_in d h

theorem skeleton_colimit (n : ℕ) (size : ∀ m < n, Small.{u} (K.nonDegenerate m)) :
    HasColimit ((below K n).ι ≫ d) := by
  induction n with
  | zero =>
    rw [empty]
    letI := (StableSquare.criterion k).quasi
    exact colimit_of_iso _ (emptyIso d) (StableSquare.criterion k).initial
  | succ n ih =>
    letI := size n (Nat.lt_succ_self n)
    exact successor d (equivShrink.{u} (K.nonDegenerate n)).symm
      (ih (fun m h => size m (Nat.lt_succ_of_lt h)))

/-- Bounded-dimensional diagrams may have infinitely many cells in
each dimension, within the coproduct universe. -/
theorem bounded_colimit (n : ℕ) (size : ∀ m < n, Small.{u} (K.nonDegenerate m))
    (bound : ∀ m, ∀ _ : K.nonDegenerate m, m < n) : HasColimit d := by
  letI := (StableSquare.criterion k).quasi
  exact complete d (through K n) bound (skeleton_colimit d n size)

end GLCFoundations.CoherentNerve.Cocones.Assembly.Layer
