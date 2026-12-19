import GLCOverlapDescent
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
open Cylinder (sides side side_eq)
open PathExtension (endpoint)

theorem contracts (X : SSet.{u+1}) (h : ∀ {P : SSet.{u+1}} (A : P.Subcomplex)
    (m : (A : SSet) ⟶ X), ∃ H : P ⟶ X, A.ι ≫ H = m) :
    Reflection.contracts X := by
  let D : (𝟙_ SSet.{u+1}).Subcomplex := ⊥
  let f : (D : SSet) ⟶ X := {
    app _ x := False.elim x.property
    naturality _ _ _ := funext fun x => False.elim x.property }
  obtain ⟨c,_⟩ := h D f
  let a : Fin 2 → (X ⟶ X) := Fin.cases (ChosenFiniteProducts.toUnit X ≫ c) (fun _ => 𝟙 _)
  let m : (sides X : SSet) ⟶ X := {
    app t z := (a (side z.property)).app t z.val.1
    naturality := by
      intro t s φ
      funext z
      have e : side ((sides X).map φ z.property) = side z.property :=
        side_eq _ (congrArg (EndpointPath.I.map φ) z.property.choose_spec)
      change (a (side ((sides X).map φ z.property))).app s _ = _
      rw [e]
      exact congrFun ((a (side z.property)).naturality φ) z.val.1 }
  obtain ⟨H,r⟩ := h _ m
  have eq (j) : PathExtension.endpoint _ j ≫ H = a j := by
    apply NatTrans.ext
    funext t x
    let z : (sides X).obj t := ⟨(x,clock t j),j,rfl⟩
    exact (congrFun (NatTrans.congr_app r t) z).trans
      (congrArg (fun i => (a i).app t x) (side_eq z.property (j := j) rfl))
  exact ⟨c,H,eq 0,eq 1⟩

open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)

/-- Sufficient criterion only. The overlap hypothesis has to be established
at the unchanged apex, including the empty parameter boundary. -/
theorem initial_of_descent {k : Type u} [Field k] {J : Type u} [SmallCategory J]
    {g : shape J ⟶ ambient k} {B : Ch k} {w : ConeData g 0}
    (h : ∀ (z : ConeData (g ≫ Spaces.toSpaces B) 0) {P : SSet.{u+1}}
      (A : P.Subcomplex) (m : (A : SSet) ⟶ Out (mapped B w) z), Descent B w z m) :
    IsColimitVertex (g ≫ Spaces.toSpaces B) (mapped B w) := by
  letI := Spaces.quasicategory.{u}
  exact ⟨Assembly.under_quasi _,fun z =>
    contracts _ (fun A m => extend_family (h z A m))⟩

end GLCFoundations.FilteredField.Overlap
