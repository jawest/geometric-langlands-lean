import GLCViableFinite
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

/-- The actual old values, including all their mixed cells, can
still be kept when imposing *any one finite batch* of new cells.
No compatible choice between different batches is requested. -/
def Room (u : Chart a α) : Prop :=
  ∀ W : K.Subcomplex, Testable W → ∃ v : Chart a α, u ≤ v ∧ W ≤ v.dom

theorem Room.below {u v : Chart a α} (r : Room v) (h : u ≤ v) : Room u := by
  intro W e
  obtain ⟨z,k,l⟩ := r W e
  exact ⟨z,h.trans k,l⟩

def narrow (v : Chart a α) {W : K.Subcomplex} (e : W ≤ v.dom) : Chart a α where
  dom := W
  val := v.val ≫ shrink b y e
  tipEq := v.tipEq
  rel := by rw [← assoc,v.rel]; rfl

theorem narrow_le (v : Chart a α) {W : K.Subcomplex} (e : W ≤ v.dom) :
    narrow v e ≤ v := ⟨e,fun _ _ _ _ _ _ => rfl⟩

theorem common {u v w : Chart a α} (p : u ≤ w) (q : v ≤ w) : u.Agree v :=
  fun t x s z h k => (p.2 t x s z h (p.1 s h)).trans (q.2 t x s z k (p.1 s h)).symm

/-- A limit step. Capture the intersection of the new finite test
with the whole union at one old stage. Keep only the restriction
of the stage's answer to the new test before gluing it to the union. -/
theorem union (C : Set (Chart a α)) (j : C.Nonempty)
    (dir : DirectedOn (· ≤ ·) C) (r : ∀ u ∈ C, Room u) :
    ∃ z : Chart a α, Room z ∧ (∀ u ∈ C, u ≤ z) ∧
      ∀ t (x : K.obj t), x ∈ z.dom.obj t ↔ ∃ u ∈ C, x ∈ u.dom.obj t := by
  obtain ⟨v,hv⟩ := j
  haveI : Nonempty C := ⟨⟨v,hv⟩⟩
  obtain ⟨z,h,e⟩ := Chart.upper (Matching.rim v) C (by
    intro u hu w hw
    obtain ⟨k,_,p,q⟩ := dir u hu w hw
    exact common p q)
  refine ⟨z,?_,h,e⟩
  intro W l
  obtain ⟨i,bound⟩ := l (fun u : C => u.val.dom) (by
    intro i k
    obtain ⟨m,hm,p,q⟩ := dir _ i.property _ k.property
    exact ⟨⟨m,hm⟩,p.1,q.1⟩) z.dom (by
      intro t x hx
      obtain ⟨u,hu,k⟩ := (e t x).mp hx
      exact ⟨⟨u,hu⟩,k⟩)
  obtain ⟨w,k,m⟩ := r _ i.property W l
  have g : z.Agree (narrow w m) := by
    intro t x s a p q
    have f := bound s (show a ∈ (z.dom ⊓ W).obj s from ⟨p,q⟩)
    exact ((h _ i.property).2 t x s a f p).symm.trans (k.2 t x s a f (m s q))
  obtain ⟨o,p,q,_⟩ := Chart.merge (Matching.rim z) g
  exact ⟨o,p,q.1⟩

theorem maximal (u : Chart a α) (r : Room u) :
    ∃ z : Chart a α, u ≤ z ∧ Room z ∧ ∀ v, Room v → z ≤ v → v ≤ z := by
  obtain ⟨z,p,h⟩ := zorn_le_nonempty₀ {v : Chart a α | Room v} (by
    intro C hC j w hw
    obtain ⟨z,g,k,_⟩ := union C ⟨w,hw⟩ j.directedOn (fun _ h => hC h)
    exact ⟨z,g,k⟩) u r
  exact ⟨z,p,h.1,fun _ h' l => h.2 h' l⟩

end GLCFoundations.FilteredField.Viable
