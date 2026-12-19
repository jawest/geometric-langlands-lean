import GLCViableAdjust
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Viable
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (clock)
open SpaceBridge (Out)
open Overlap (Chart view seen cut)
open Matching (shrink)
open Assembly (Covers)
open FieldStages.Weights.Telescope.Ordinal (right_lifting)
open EndpointPath (I hold)
variable {X Y Z S K P : SSet.{u+1}} {n : ℕ} {t s : SimplexCategoryᵒᵖ}
open Legs (OnBoundary)


variable {d : K ⟶ S} {b y : ConeData d 0} {A : P.Subcomplex}
  {a : (A : SSet) ⟶ Out b y} {α : P ⟶ Right.space b.tip y.tip}

/-- Beyond some finite test T, restrictions to the new domain can
be moved relative to A into a finite list. These representatives are
local choices only, with no feasibility assumption for future tests. -/
def Few (u : Chart a α) (W : K.Subcomplex) : Prop :=
  ∃ (T : K.Subcomplex) (_ : Testable T) (s : Finset (Chart a α)),
    (∀ v ∈ s, u ≤ v ∧ v.dom = u.dom ⊔ W) ∧
    ∀ x : Chart a α, u ≤ x → T ≤ x.dom → W ≤ x.dom → ∃ v ∈ s, Adjust x v

theorem exclude (s : Finset (Chart a α)) (bad : ∀ v ∈ s, ¬Room v)
    {T : K.Subcomplex} (t : Testable T) :
    ∃ U : K.Subcomplex, Testable U ∧ T ≤ U ∧
      ∀ v ∈ s, ∀ w : Chart a α, v ≤ w → ¬ U ≤ w.dom := by
  induction s using Finset.induction_on with
  | empty => exact ⟨T,t,le_rfl,fun v h => by simp at h⟩
  | @insert v s _ ih =>
    obtain ⟨U,p,i,g⟩ := ih (fun w h => bad w (Finset.mem_insert_of_mem h))
    have f := bad v (Finset.mem_insert_self _ _)
    unfold Room at f
    push_neg at f
    obtain ⟨V,h,r⟩ := f
    refine ⟨U ⊔ V,p.sup h,i.trans le_sup_left,?_⟩
    intro z hz w l m
    rcases Finset.mem_insert.mp hz with rfl|a
    · exact r w l (le_sup_right.trans m)
    exact g _ a w l (le_sup_left.trans m)

variable [SSet.Quasicategory S]

/-- At least one representative survives every future finite test.
This uses an actual relative cylinder lift, with its endpoint again
over the original apex. -/
theorem successor {u : Chart a α} (r : Room u) {W : K.Subcomplex}
    (l : Testable W) (f : Few u W) :
    ∃ v : Chart a α, u ≤ v ∧ v.dom = u.dom ⊔ W ∧ Room v := by
  obtain ⟨T,t,s,bounds,cover⟩ := f
  by_contra h
  have bad (v) (hv : v ∈ s) : ¬Room v :=
    fun k => h ⟨v,(bounds v hv).1,(bounds v hv).2,k⟩
  obtain ⟨U,p,i,g⟩ := exclude s bad (t.sup l)
  obtain ⟨x,k,m⟩ := r U p
  obtain ⟨v,hv,e⟩ := cover x k (le_sup_left.trans (i.trans m)) (le_sup_right.trans (i.trans m))
  obtain ⟨w,q,j⟩ := exact_adjust e
  exact g v hv w q (by rw [j]; exact m)

/-- Conditional completion from a fixed starting prescription.
Only one missing simplex per viable proper chart needs a finite
relative list, which may depend on the whole chart. -/
theorem complete (u : Chart a α) (r : Room u)
    (f : ∀ v : Chart a α, u ≤ v → Room v → v.dom ≠ ⊤ →
      ∃ (n : ℕ) (x : K _⦋n⦌), x ∉ v.dom.obj _ ∧ Few v (generated x)) :
    ∃ z : Chart a α, u ≤ z ∧ z.dom = ⊤ := by
  obtain ⟨z,l,k,m⟩ := maximal u r
  refine ⟨z,l,?_⟩
  by_contra h
  obtain ⟨n,x,i,g⟩ := f z l k h
  obtain ⟨v,p,q,t⟩ := successor k (testable x) g
  have j : generated x ≤ v.dom := by rw [q]; exact le_sup_right
  exact i ((j.trans (m v t p).1) _ (contains x))

end GLCFoundations.FilteredField.Viable
