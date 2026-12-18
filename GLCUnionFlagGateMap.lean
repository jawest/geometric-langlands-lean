import GLCUnionFlagGate
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Resolution
variable {J : Type u} {k : Type u} [Field k] (F : J → Ch k) (A : Ch k)
variable {n m p q : ℕ} {t r : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} q}
open FiniteSupport (small put enter takeAt up)

theorem gate_send (f : ⦋q⦌ ⟶ ⦋p⦌) (u : (Right.leg j).obj t) (a : I.obj t) (r) (x : V.{u} (p+1)) :
    old x ∈ ((gate (send f u) a).obj r).I ↔
      ∃ z, old z ∈ ((gate u a).obj r).I ∧ act (Right.extend f) z = x := by
  simp only [gate_mem,send_old]
  constructor
  · rintro (⟨_,⟨z,h,rfl⟩,rfl⟩|⟨h,rfl⟩)
    · exact ⟨_,.inl ⟨_,h,rfl⟩,act_old f z⟩
    exact ⟨_,.inr ⟨h,rfl⟩,act_end f⟩
  rintro ⟨_,(⟨z,h,rfl⟩|⟨h,rfl⟩),rfl⟩
  · exact .inl ⟨_,⟨z,h,rfl⟩,(act_old f z).symm⟩
  exact .inr ⟨h,(act_end f).symm⟩

theorem gate_pre (x : (paths i' i).obj t) (u : (Right.leg i).obj t) (a : I.obj t) :
    gate (Right.join (before x) u) a =
    Right.join (before (i' := old i') (i := old i) (before x)) (gate u a) := by
  apply Prism.has_ext (m := t.unop.len)
  intro r z
  rw [Prism.Has,gate_mem]
  change _ ↔ (∃ y, y ∈ (before x |>.obj r.down).I ∧ old y = old z) ∨ old z ∈ ((gate u a).obj _).I
  rw [gate_mem]
  constructor
  · rintro (⟨w,(h|h),rfl⟩|h)
    · exact .inl ⟨_,h,rfl⟩
    · exact .inr (.inl ⟨_,h,rfl⟩)
    exact .inr (.inr h)
  rintro (⟨w,h,e⟩|⟨w,h,rfl⟩|h)
  · obtain ⟨v,g,rfl⟩ := h
    exact .inl ⟨v,.inl ⟨v,g,rfl⟩,old_inj e⟩
  · exact .inl ⟨_,.inr h,rfl⟩
  exact .inr h

end Resolution
end GLCFoundations.Spaces.Subsets
