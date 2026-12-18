import GLCSubstageOrder
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex
open scoped Classical
open FieldStages.Weights (Ch)
variable {k : Type u} [Field k] {X Y A : Ch k}

abbrev VectorAt (X : Ch k) := Σ i : ℤ, X.X i

def deriv (v : VectorAt X) : VectorAt X :=
  ⟨v.1+1,(X.d v.1 (v.1+1)).hom v.2⟩

abbrev entries (s : Finset (VectorAt X)) (j : ℤ) : Set (X.X j) :=
  (fun x => (⟨j,x⟩ : VectorAt X)) ⁻¹' ((s : Set (VectorAt X)) ∪ deriv '' (s : Set (VectorAt X)))

theorem hit (s : Finset (VectorAt X)) {i : ℤ} (x : X.X i)
    (h : (⟨i,x⟩ : VectorAt X) ∈ s) (j : ℤ) :
    (X.d i j).hom x ∈ Submodule.span k (entries s j) := by
  by_cases r : i+1 = j
  · subst j
    exact Submodule.subset_span (Or.inr ⟨⟨i,x⟩,h,rfl⟩)
  rw [X.shape i j r]
  exact zero_mem _

/-- One differential per generator suffices because d² = 0. -/
def generated (s : Finset (VectorAt X)) : Stage X where
  W i := Submodule.span k (entries s i)
  closed i j x hx := by
    suffices Submodule.span k (entries s i) ≤
        (Submodule.span k (entries s j)).comap (X.d i j).hom from this hx
    apply Submodule.span_le.mpr
    rintro a (ha|⟨⟨l,b⟩,_,e⟩)
    · exact hit s a ha j
    change (⟨l+1,(X.d l (l+1)).hom b⟩ : VectorAt X) = ⟨i,a⟩ at e
    cases e
    change ((X.d l (l+1) ≫ X.d (l+1) j).hom b) ∈ Submodule.span k (entries s j)
    rw [X.d_comp_d]
    exact zero_mem _
  finite i := Module.Finite.iff_fg.mpr (Submodule.fg_span
    ((s.finite_toSet.union (s.finite_toSet.image deriv)).preimage
      (fun _ _ _ _ e => eq_of_heq (Sigma.mk.inj e).2)))
  support := by
    apply ((s.finite_toSet.union (s.finite_toSet.image deriv)).image Sigma.fst).subset
    intro i hi
    refine Classical.byContradiction fun h => ?_
    change Submodule.span k (entries s i) ≠ ⊥ at hi
    apply hi
    have a : entries s i = ∅ := by
      ext x
      exact iff_of_false (fun hx => h ⟨⟨i,x⟩,hx,rfl⟩) (by simp)
    rw [a,Submodule.span_empty]

theorem contains {s : Finset (VectorAt X)} {i : ℤ} {x : X.X i}
    (h : (⟨i,x⟩ : VectorAt X) ∈ s) : x ∈ (generated s).W i :=
  Submodule.subset_span (Or.inl h)

theorem generated_le (s : Finset (VectorAt X)) (S : Stage X) :
    generated s ≤ S ↔ ∀ v ∈ s, v.2 ∈ S.W v.1 := by
  constructor
  · rintro h ⟨i,x⟩ hx
    exact h i (contains hx)
  intro h i
  apply Submodule.span_le.mpr
  rintro a (ha|⟨v,hv,e⟩)
  · exact h ⟨i,a⟩ ha
  exact (show ∀ w : VectorAt X, w = ⟨i,a⟩ → w.2 ∈ S.W w.1 → a ∈ S.W i by
    rintro _ rfl h; exact h) _ e (S.closed _ _ _ (h _ hv))

end GLCFoundations.FiniteSubcomplex
