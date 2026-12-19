import GLCViableUnion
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


abbrev Cell (K : SSet.{u+1}) := Σ n, K _⦋n⦌
def batch (F : Finset (Cell K)) : K.Subcomplex :=
  F.sup (fun z => generated z.2)

theorem batch_le {F : Finset (Cell K)} {W : K.Subcomplex} :
    batch F ≤ W ↔ ∀ z ∈ F, z.2 ∈ W.obj _ := by
  unfold batch
  rw [Finset.sup_le_iff]
  exact ⟨fun h z m => h z m _ (contains z.2),fun h z m => generated_le (h z m)⟩

theorem finite_batch (F : Finset (Cell K)) : Testable (batch F) := by
  unfold batch
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    intro ι _ G _ U _
    exact ⟨Classical.arbitrary ι,fun _ _ h => False.elim h.2⟩
  | insert a F _ ih =>
    rw [Finset.sup_insert]
    exact Testable.sup (testable a.2) ih

theorem monotone : Monotone (batch (K:=K)) := by
  intro F G h
  exact batch_le.mpr (fun z m => batch_le.mp (le_refl (batch G)) z (h m))

/-- No infinite domain obligation is hidden in Testable. -/
theorem finitely_generated {W : K.Subcomplex} (t : Testable W) :
    ∃ F : Finset (Cell K), W = batch F := by
  let keep := fun z : Cell K => z.2 ∈ W.obj _
  let B := fun F : Finset (Cell K) => batch (F.filter keep)
  have le (F G : Finset (Cell K)) (h : F ≤ G) : B F ≤ B G :=
    monotone (Finset.filter_subset_filter keep h)
  obtain ⟨F,h⟩ := t B (fun i j => ⟨i ⊔ j,le _ _ le_sup_left,le _ _ le_sup_right⟩) W (by
    intro s z hz
    let p : Cell K := ⟨s.unop.len,z⟩
    refine ⟨{p},?_⟩
    exact batch_le.mp (le_refl (B {p})) p
      (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz⟩))
  rw [inf_idem] at h
  exact ⟨F.filter keep,le_antisymm h (batch_le.mpr (fun _ m => (Finset.mem_filter.mp m).2))⟩

variable {d : K ⟶ S} {b y : ConeData d 0} {A : P.Subcomplex}
  {a : (A : SSet) ⟶ Out b y} {α : P ⟶ Right.space b.tip y.tip}

theorem room_iff (u : Chart a α) :
    Room u ↔ ∀ F : Finset (Cell K), ∃ v : Chart a α, u ≤ v ∧ ∀ z ∈ F, z.2 ∈ v.dom.obj _ := by
  constructor
  · intro h F
    obtain ⟨v,k,l⟩ := h _ (finite_batch F)
    exact ⟨v,k,batch_le.mp l⟩
  intro h W t
  obtain ⟨F,rfl⟩ := finitely_generated t
  obtain ⟨v,k,l⟩ := h F
  exact ⟨v,k,batch_le.mpr l⟩

theorem of_windows {J : Type u} [SmallCategory J] {d : shape J ⟶ S}
    {b y : ConeData d 0} {a : (A : SSet) ⟶ Out b y}
    {α : P ⟶ Right.space b.tip y.tip} (u : Chart a α)
    (h : ∀ w : Windows.Bounds J, ∃ v : Chart a α, u ≤ v ∧ Windows.part w ≤ v.dom) : Room u := by
  apply (room_iff u).mpr
  intro F
  choose w hw using (fun z : Cell (shape J) => Windows.exhaust _ z.2)
  obtain ⟨v,k,l⟩ := h (F.sup w)
  exact ⟨v,k,fun z m => l _ (Windows.increasing (Finset.le_sup (f:=w) m) _ (hw z))⟩

end GLCFoundations.FilteredField.Viable
