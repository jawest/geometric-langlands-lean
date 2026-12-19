import GLCViableChoice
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

/-- The hypothesis is needed only above the selected initial chart,
and only for charts on which every finite test is feasible. -/
def Options (u : Chart a α) : Prop :=
  ∀ v : Chart a α, u ≤ v → Room v → v.dom ≠ ⊤ →
    ∃ (n : ℕ) (x : K _⦋n⦌), x ∉ v.dom.obj _ ∧ Few v (generated x)

theorem solution [SSet.Quasicategory S] (u : Chart a α) (r : Room u) (h : Options u) :
    ∃ H : P ⟶ Out b y, A.ι ≫ H = a ∧ H ≫ Maps.act (target d) b y = α ∧
      H ≫ cut u.dom b y = u.val := by
  obtain ⟨z,p,q⟩ := complete u r h
  let f : K ⟶ (z.dom : SSet) := {
    app _ x := ⟨x,by rw [q];trivial⟩
    naturality _ _ _ := rfl }
  let R := restrict (d := z.dom.ι ≫ d) f (show f ≫ z.dom.ι ≫ d = d from rfl)
  refine ⟨z.val ≫ Maps.act R _ _,?_,?_,?_⟩
  · rw [← assoc,z.rel]
    rfl
  · apply NatTrans.ext
    funext t x
    exact Subtype.ext (z.tipEq t x)
  exact restrict_eq p

open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)

/-- Conditional only. Each target and parameter boundary needs a
single apex, one viable seed and the finite relative lists above it. -/
theorem initial {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    {g : shape J ⟶ ambient k} {B : Ch k} {w : ConeData g 0}
    (h : ∀ (z : ConeData (g ≫ Spaces.toSpaces B) 0) {P : SSet.{u+1}}
      (A : P.Subcomplex) (m : (A : SSet) ⟶ Out (Overlap.mapped B w) z),
      ∃ (α : P ⟶ Right.space (Overlap.mapped B w).tip z.tip) (u : Chart m α),
        Room u ∧ Options u) :
    IsColimitVertex (g ≫ Spaces.toSpaces B) (Overlap.mapped B w) := by
  letI := Spaces.quasicategory.{u}
  refine ⟨Assembly.under_quasi _,fun z => Overlap.contracts _ ?_⟩
  intro P A m
  obtain ⟨_,u,r,o⟩ := h z A m
  obtain ⟨H,e,_⟩ := solution u r o
  exact ⟨H,e⟩

end GLCFoundations.FilteredField.Viable
