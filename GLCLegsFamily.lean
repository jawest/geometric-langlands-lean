import GLCLegsWindow
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Legs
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

variable {d : K ⟶ S} {b y : ConeData d 0} {A : P.Subcomplex}
  {a : (A : SSet) ⟶ Out b y} {α : P ⟶ Right.space b.tip y.tip}
  [SSet.Quasicategory S] {W V : K.Subcomplex} {c : EndCap (𝟙 (W : SSet))}

/-- Old charts can omit the common vertex and the cone legs.
For an actual family with a common apex and agreement on all overlaps,
a single relative homotopy test on the union is necessary and sufficient.
No finiteness of this family or closure of its domains is needed. -/
theorem family (h : Matching.Stable c V) {ι : Type u} (j : ι)
    (f : ι → Chart a α) (e : ∀ i k, (f i).Agree (f k)) (l : ∀ i, (f i).dom ≤ W) :
    ∃ u : Chart a α, (∀ i, f i ≤ u) ∧ u.dom ≤ W ∧
      (∀ t (z : K.obj t), z ∈ u.dom.obj t ↔ ∃ i, z ∈ (f i).dom.obj t) ∧
      ((∃ v : Chart a α, v.dom = W ∧ ∀ i, f i ≤ v) ↔ Pass u h) := by
  obtain ⟨u,p,w⟩ := Chart.upper (Matching.rim (f j)) (Set.range f) (by
    rintro _ ⟨i,rfl⟩ _ ⟨k,rfl⟩
    exact e i k)
  have m (i) := p (f i) ⟨i,rfl⟩
  have cover (t) (z : K.obj t) : z ∈ u.dom.obj t ↔ ∃ i, z ∈ (f i).dom.obj t := by
    rw [w]
    constructor
    · rintro ⟨_,⟨i,rfl⟩,a⟩
      exact ⟨i,a⟩
    · rintro ⟨i,a⟩
      exact ⟨f i,⟨i,rfl⟩,a⟩
  have sub : u.dom ≤ W := by
    intro t z a
    obtain ⟨i,hi⟩ := (cover t z).mp a
    exact l i _ hi
  refine ⟨u,m,sub,cover,?_⟩
  rw [← neighbor_iff]
  constructor
  · rintro ⟨v,hv,r⟩
    refine ⟨v,hv,?_⟩
    intro t x s z a b
    obtain ⟨i,hi⟩ := (cover s z).mp a
    exact ((m i).2 t x s z hi a).symm.trans ((r i).2 t x s z hi b)
  · rintro ⟨v,hv,r⟩
    have uv : u ≤ v := ⟨hv.symm ▸ sub,r⟩
    exact ⟨v,hv,fun i => (m i).trans uv⟩

end GLCFoundations.FilteredField.Legs
