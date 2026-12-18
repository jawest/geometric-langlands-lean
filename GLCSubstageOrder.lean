import GLCDiscardTest
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex
open scoped Classical
open FieldStages.Weights (Ch)
variable {k : Type u} [Field k] {X Y A : Ch k}

/-- Actual graded subspaces of X stable under d, ordered by inclusion. -/
@[ext] structure Stage (X : Ch k) where
  W : ∀ i, Submodule k (X.X i)
  closed : ∀ i j, ∀ x ∈ W i, (X.d i j).hom x ∈ W j
  finite : ∀ i, FiniteDimensional k (W i)
  support : {i | W i ≠ ⊥}.Finite

namespace Stage
instance order : PartialOrder (Stage X) :=
  PartialOrder.lift W (fun _ _ e => Stage.ext e)

theorem le_def {S T : Stage X} : S ≤ T ↔ ∀ i, S.W i ≤ T.W i := Iff.rfl

def join (S T : Stage X) : Stage X where
  W i := S.W i ⊔ T.W i
  closed i j x hx := by
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,S.closed i j _ ha,_,T.closed i j _ hb,rfl⟩
  finite i := by
    letI := S.finite i
    letI := T.finite i
    infer_instance
  support := (S.support.union T.support).subset (by
    intro i h
    change S.W i ≠ ⊥ ∨ T.W i ≠ ⊥
    by_contra! e
    exact h (by rw [e.1,e.2,sup_bot_eq]))

instance upper : SemilatticeSup (Stage X) where
  sup := join
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h g i := sup_le (h i) (g i)

def empty (X : Ch k) : Stage X where
  W _ := ⊥
  closed i j x h := by rw [show x = 0 by simpa using h,map_zero];exact zero_mem _
  finite _ := by infer_instance
  support := by simp

instance bottom : OrderBot (Stage X) where
  bot := empty X
  bot_le _ _ := bot_le

theorem filtered (X : Ch k) : IsFiltered (Stage X) := by infer_instance
end Stage
end GLCFoundations.FiniteSubcomplex
