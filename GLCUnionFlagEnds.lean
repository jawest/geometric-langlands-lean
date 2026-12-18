import GLCUnionFlagAct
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

theorem gate_one (u : (Right.leg i).obj t) :
    gate u (clock t 1) = Right.join (before (i' := old i) (i := endPt p) u)
      (startAt (endPt p) t) := by
  apply Prism.has_ext (m := t.unop.len)
  intro r z
  rw [Prism.Has,gate_mem]
  change _ ↔ (∃ y, y ∈ (u.obj r.down).I ∧ old y = old z) ∨
    old z ∈ ((send (focus (endPt p)) (seed t)).obj r.down).I
  rw [send_old]
  constructor
  · rintro (⟨x,h,rfl⟩|⟨_,rfl⟩)
    · exact .inl ⟨_,h,rfl⟩
    exact .inl ⟨_,(u.obj _).right,rfl⟩
  rintro (⟨_,h,e⟩|⟨_,_,rfl⟩)
  · have l := old_inj e
    subst z
    rename_i x
    obtain ⟨x,rfl⟩|rfl := casesPt x
    · exact .inl ⟨x,h,rfl⟩
    exact .inr ⟨rfl,rfl⟩
  exact .inr ⟨rfl,rfl⟩

variable {F A}
abbrev vertexAt (s : Finset J) (x : (small F A).obj t) (h : In x s) : (bar F A).obj t :=
  gen ⟨0,ComposableArrows.mk₀ s,first 0,seed t,x,h⟩

theorem time_one (s : Finset J) (z : Token F A t) :
    gen (add s z (clock t 1)) = vertexAt s ((mask F A s).app t z.x)
      (by unfold In;rw [masks,inf_idem]) := by
  simp only [add,gate_one]
  let d := cap s z.d
  have a : In ((mask F A s).app t z.x) (d.obj (old z.i).down) := by
    unfold d;rw [cap_old];exact z.h.cap s
  refine (Quot.sound (Rel.pre d (i' := old z.i) (i := endPt z.p) z.u (startAt _ t) _ a)).trans ?_
  have l : ComposableArrows.mk₀ s = res d (focus (endPt.{u} z.p)) :=
    ComposableArrows.ext₀ (cap_end s z.d).symm
  exact (change_of (focus (endPt.{u} z.p)) l (j := first 0) (i := endPt _) rfl
    (v := startAt _ t) (u := seed t) (send_old _ _)).symm

theorem time_zero (s : Finset J) (z : Token F A t) :
    gen (add s z (clock t 0)) = gen (clip s z) := by
  simp only [add,gate_zero,clip]
  exact (change_of (Right.initial z.p) (cap_front s z.d).symm (j := z.i) (i := old z.i)
    rfl (send_old _ _)).symm

end Resolution
end GLCFoundations.Spaces.Subsets
