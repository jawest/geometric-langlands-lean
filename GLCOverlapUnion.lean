import GLCOverlapIntersection
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Overlap
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (reverse clock)
open CoherentNerve.Right ( tip extend arr)
open Lifting (BeforeLast Horn Kept)
open Cylinder (route route_start route_end)
local notation "𝕀" => EndpointPath.I
variable {X Y S K L P : SSet.{u+1}} {n : ℕ} {t s : SimplexCategoryᵒᵖ}
open SpaceBridge (Out)
variable {d : K ⟶ S} {b y : ConeData d 0} {A : P.Subcomplex} {m : (A : SSet) ⟶ Out b y}
  {α : P ⟶ Right.space b.tip y.tip}
namespace Chart
variable (r : A.ι ≫ α = m ≫ Maps.act (target d) b y)
include r

/-- The union uses equality on mixed cells in all parameter degrees. -/
theorem upper (C : Set (Chart m α)) (h : ∀ u ∈ C, ∀ v ∈ C, u.Agree v) :
    ∃ z : Chart m α, (∀ v ∈ C, v ≤ z) ∧
      ∀ t (x : K.obj t), x ∈ z.dom.obj t ↔ ∃ v ∈ C, x ∈ v.dom.obj t := by
  let U : K.Subcomplex := {
    obj t x := ∃ v ∈ C, x ∈ v.dom.obj t
    map φ _ a := by obtain ⟨v,h,e⟩ := a; exact ⟨v,h,v.dom.map φ e⟩ }
  have cov : ∀ t (x : K.obj t), x ∈ U.obj t → ∃ v ∈ C, x ∈ v.dom.obj t := fun _ _ e => e
  exact ⟨join cov h r,fun v hv => below cov h r hv (fun _ _ e => ⟨v,hv,e⟩),fun _ _ => Iff.rfl⟩

theorem merge {u v : Chart m α} (h : u.Agree v) :
    ∃ z : Chart m α, u ≤ z ∧ v ≤ z ∧ z.dom = u.dom ⊔ v.dom := by
  obtain ⟨z,t,c⟩ := upper r {u,v} (by
    intro a ha b hb
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      first | exact h | exact h.symm | exact fun _ _ _ _ _ _ => rfl)
  have a := t u (by simp)
  have b := t v (by simp)
  refine ⟨z,a,b,le_antisymm ?_ (sup_le a.1 b.1)⟩
  intro t x hx
  obtain ⟨w,hw,l⟩ := (c t x).mp hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
  rcases hw with rfl|rfl
  · exact .inl l
  exact .inr l

theorem maximal : ∃ z : Chart m α, ∀ v, z ≤ v → v ≤ z := by
  obtain ⟨o,_,_⟩ := upper r ∅ (fun _ h => False.elim h)
  obtain ⟨z,_,h⟩ := zorn_le_nonempty₀ (Set.univ : Set (Chart m α)) (by
    intro c _ t _ _
    obtain ⟨v,l,_⟩ := upper r c (by
      intro u hu v hv
      by_cases h : u = v
      · subst v; exact fun _ _ _ _ _ _ => rfl
      rcases t hu hv h with e|e
      · exact e.2
      exact e.2.symm)
    exact ⟨v,trivial,l⟩) o trivial
  exact ⟨z,fun v => h.2 (Set.mem_univ v)⟩

omit r in
theorem finish (u : Chart m α) (h : u.dom = ⊤) : Solved (target d) A m α := by
  let f : K ⟶ (u.dom : SSet) := {
    app _ x := ⟨x,by rw [h];trivial⟩
    naturality _ _ _ := rfl }
  let R := restrict (d := u.dom.ι ≫ d) f (show f ≫ u.dom.ι ≫ d = d from rfl)
  refine ⟨u.val ≫ Maps.act R _ _,?_,?_⟩
  · rw [← assoc,u.rel]
    rfl
  apply NatTrans.ext
  funext t x
  exact Subtype.ext (u.tipEq t x)

end Chart

end GLCFoundations.FilteredField.Overlap
