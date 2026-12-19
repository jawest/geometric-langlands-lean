import GLCLegsWall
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

variable {r : X ⟶ Z} {p : X ⟶ Y} {A : P.Subcomplex} {a : (A : SSet) ⟶ X}

/-- A parameter family on the tip piece, with just the given boundary. -/
def AtTip (A : P.Subcomplex) (a : (A : SSet) ⟶ X) (r : X ⟶ Z) :=
  {v : P ⟶ Z // A.ι ≫ v = a ≫ r}

theorem lift_tip (hr : Covers r) (v : AtTip A a r) :
    ∃ F : P ⟶ X, A.ι ≫ F = a ∧ F ≫ r = v.val := by
  haveI := right_lifting hr A.ι
  have sq : CommSq a A.ι r v.val := ⟨v.property.symm⟩
  exact ⟨sq.lift,sq.fac_left,sq.fac_right⟩

/-- A reference is obtained solely from the tip family and boundary. -/
def reference (hr : Covers r) (v : AtTip A a r) := (lift_tip hr v).choose

/-- The test takes place in the old right mapping space. Its answer
is independent of the choice used to build the reference. -/
theorem relative_iff (hp : Cylinder.Left p) (hr : Covers r)
    (old : P ⟶ Y) (F : AtTip A a r → (P ⟶ X))
    (rel : ∀ v, A.ι ≫ F v = a) (proj : ∀ v, F v ≫ r = v.val) :
    (∃ H : P ⟶ X, A.ι ≫ H = a ∧ H ≫ p = old) ↔
      ∃ v : AtTip A a r, OnBoundary A (a ≫ p) (F v ≫ p) old := by
  constructor
  · rintro ⟨H,h,rfl⟩
    let v : AtTip A a r := ⟨H ≫ r,by rw [← assoc,h]⟩
    exact ⟨v,compare A hr p a (rel v) h (proj v)⟩
  rintro ⟨v,D,l,k,o⟩
  obtain ⟨H,w,_,e⟩ := Cylinder.lift hp A D (F v) (hold _ ≫ a)
    (fun t x => (l t x).symm) (fun t x i => (o t x i).symm)
    (fun t x => (congrFun (NatTrans.congr_app (rel v) t) x).symm)
  refine ⟨PathExtension.endpoint _ 1 ≫ H,?_,?_⟩
  · apply NatTrans.ext
    funext t x
    exact e t x (clock _ 1)
  apply NatTrans.ext
  funext t x
  exact (congrFun (NatTrans.congr_app w t) (x,clock t 1)).trans (k t x)

theorem criterion (hp : Cylinder.Left p) (hr : Covers r) (a : (A : SSet) ⟶ X) (old : P ⟶ Y) :
    (∃ H : P ⟶ X, A.ι ≫ H = a ∧ H ≫ p = old) ↔
      ∃ v : AtTip A a r, OnBoundary A (a ≫ p) (reference hr v ≫ p) old :=
  relative_iff hp hr old (reference hr) (fun v => (lift_tip hr v).choose_spec.1)
    (fun v => (lift_tip hr v).choose_spec.2)

end GLCFoundations.FilteredField.Legs
