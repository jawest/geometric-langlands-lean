import GLCLimitSequential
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

theorem push_apply (b : U ⟶ V) (c : V ⟶ W) (x : mappingHomology k n A U) :
    (push n A c).hom ((push n A b).hom x) = (push n A (b ≫ c)).hom x :=
  congrArg (fun g => ModuleCat.Hom.hom g x) (push_comp n A b c)

theorem push_zero (x : mappingHomology k n A U) :
    (push n A (0 : U ⟶ V)).hom x = 0 := by
  apply (encode n A V).injective
  rw [encode_push,Functor.map_zero,comp_zero,encode_zero]

theorem split_injective (b : U ⟶ V) (r : V ⟶ U) (h : b ≫ r = 𝟙 U) (A : Ch k) :
    Function.Injective (push n A b).hom := by
  intro x y e
  have w := congrArg (fun z => (push n A r).hom z) e
  dsimp only at w
  rw [push_apply,push_apply,h,push_id] at w
  exact w

theorem inject_stage
    (h : ∀ i, Function.Injective (push n A (f i)).hom) {i j : ℕ} (p : i ≤ j) :
    Function.Injective (push n A (link f p)).hom := by
  induction j,p using Nat.le_induction with
  | base =>
    rw [show link f (le_refl i) = 𝟙 _ from Functor.OfSequence.map_id f i,push_id]
    exact fun _ _ e => e
  | succ j hj ih =>
    rw [show link f (Nat.le.step hj) = link f hj ≫ f j from
      (Functor.OfSequence.map_comp f i j (j+1) hj (Nat.le_succ j)).trans
        (congrArg (fun g => link f hj ≫ g) (Functor.OfSequence.map_le_succ f j)),
      ← push_comp,ModuleCat.hom_comp]
    exact (h j).comp ih

theorem inject_leg (a : PerfectNerve.Good A)
    (h : ∀ i, Function.Injective (push n A (f i)).hom) (i : ℕ) :
    Function.Injective (push n A (legMap f i)).hom := by
  intro x y e
  obtain ⟨N,p,q,w⟩ := (detect f n a (i := i) (j := i) x y).mp e
  exact inject_stage f n h p w

end GLCFoundations.FieldStages.Weights.Telescope.Compact
