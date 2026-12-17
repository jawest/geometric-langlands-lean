import GLCLimitEncode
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

def homology (A : Ch k) : Ch k ⥤ Mod k where
  obj U := mappingHomology k n A U
  map b := push n A b
  map_id U := push_id n A U
  map_comp b c := (push_comp n A b c).symm

abbrev stages (A : Ch k) := Functor.ofSequence f ⋙ homology n A

theorem over {i j : ℕ} (h : i ≤ j) (A : Ch k) :
    push n A (link f h) ≫ push n A (legMap f j) = push n A (legMap f i) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (encode n A (telescope f)).injective
  rw [ModuleCat.hom_comp,LinearMap.comp_apply,encode_push,encode_push,encode_push,
    assoc,commute]

def cone (A : Ch k) : Cocone (stages f n A) where
  pt := mappingHomology k n A (telescope f)
  ι :=
    { app := fun i => push n A (legMap f i)
      naturality := fun _ _ h => (over f n (leOfHom h) A).trans (comp_id _).symm }

theorem represent (a : PerfectNerve.Good A) (x : mappingHomology k n A (telescope f)) :
    ∃ i, ∃ y : mappingHomology k n A (F i), (push n A (legMap f i)).hom y = x := by
  obtain ⟨i,y,h⟩ := factors f (shifted_support (support (ULift.{u} ℕ) a) (n : ℤ))
    (encode n A (telescope f) x)
  refine ⟨i,(encode n A (F i)).symm y,(encode n A (telescope f)).injective ?_⟩
  rw [encode_push,Equiv.apply_symm_apply,h]

theorem detect (a : PerfectNerve.Good A) {i j : ℕ}
    (x : mappingHomology k n A (F i)) (y : mappingHomology k n A (F j)) :
    (push n A (legMap f i)).hom x = (push n A (legMap f j)).hom y ↔
    ∃ N, ∃ (l : i ≤ N) (r : j ≤ N),
      (push n A (link f l)).hom x = (push n A (link f r)).hom y := by
  rw [← (encode n A (telescope f)).injective.eq_iff,encode_push,encode_push,
    eventually_equal f (shifted_support (support (ULift.{u} ℕ) a) (n : ℤ))]
  apply exists_congr
  intro N
  apply exists_congr
  intro l
  apply exists_congr
  intro r
  rw [← (encode n A (F N)).injective.eq_iff,encode_push,encode_push]

end GLCFoundations.FieldStages.Weights.Telescope.Compact
