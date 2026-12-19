import GLCMatchingTest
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

open Cylinder (sides side side_eq)
variable (A : P.Subcomplex)

def wall : (P ⊗ I : SSet).Subcomplex where
  obj t z := z.1 ∈ A.obj t ∨ z ∈ (sides P).obj t
  map φ _ h := h.imp (fun e => A.map φ e) (fun e => (sides P).map φ e)

variable (f : Fin 2 → (P ⟶ X)) (h : ∀ j, A.ι ≫ f j = A.ι ≫ f 0)

def paint (t) (z : (wall A).obj t) : X.obj t :=
  if l : z.val ∈ (sides P).obj t then (f (side l)).app t z.val.1 else (f 0).app t z.val.1

include h in
theorem paint_old (t) (z : (wall A).obj t) (hz : z.val.1 ∈ A.obj t) :
    paint A f t z = (f 0).app t z.val.1 := by
  unfold paint
  split
  · exact congrFun (NatTrans.congr_app (h _) t) ⟨z.val.1,hz⟩
  rfl

theorem paint_end (t) (z : (wall A).obj t) {j} (hz : z.val.2 = clock t j) :
    paint A f t z = (f j).app t z.val.1 := by
  rw [paint,dif_pos (show z.val ∈ (sides P).obj t from ⟨j,hz⟩),side_eq _ hz]

include h in
theorem paint_natural (φ : t ⟶ s) (z : (wall A).obj t) :
    paint A f s ((wall A : SSet).map φ z) = X.map φ (paint A f t z) := by
  rcases z.property with hz|⟨j,hz⟩
  · rw [paint_old A f h s ((wall A : SSet).map φ z) (A.map φ hz),paint_old A f h t z hz]
    exact congrFun ((f 0).naturality φ) z.val.1
  rw [paint_end A f s ((wall A : SSet).map φ z) (j := j) (congrArg (I.map φ) hz),paint_end A f t z hz]
  exact congrFun ((f j).naturality φ) z.val.1

def OnBoundary (a : (A : SSet) ⟶ X) (F G : P ⟶ X) : Prop :=
  ∃ H : P ⊗ I ⟶ X,
    (∀ t x, H.app t (x,clock t 0) = F.app t x) ∧
    (∀ t x, H.app t (x,clock t 1) = G.app t x) ∧
    ∀ t (x : A.obj t) i, H.app t (x.val,i) = a.app t x

/-- Two lifts with identical parameter boundary and tip data have
relatively homotopic restrictions, for every further projection. -/
theorem compare {r : X ⟶ Z} (hr : Covers r) (p : X ⟶ Y)
    (a : (A : SSet) ⟶ X) {F G : P ⟶ X} (l : A.ι ≫ F = a) (k : A.ι ≫ G = a)
    (e : F ≫ r = G ≫ r) : OnBoundary A (a ≫ p) (F ≫ p) (G ≫ p) := by
  let v : Fin 2 → (P ⟶ X) := Fin.cases F (fun _ => G)
  have hv (j) : A.ι ≫ v j = A.ι ≫ v 0 := by
    fin_cases j
    · rfl
    exact k.trans l.symm
  have rv (j) : v j ≫ r = F ≫ r := by
    fin_cases j
    · rfl
    exact e.symm
  let w : (wall A : SSet) ⟶ X := {
    app := paint A v
    naturality := fun _ _ φ => funext (paint_natural A v hv φ) }
  haveI := right_lifting hr (wall A).ι
  have sq : CommSq w (wall A).ι r (hold P ≫ F ≫ r) := by
    constructor
    apply NatTrans.ext
    funext t z
    change r.app t (paint A v t z) = _
    unfold paint
    split
    · exact congrFun (NatTrans.congr_app (rv _) t) z.val.1
    rfl
  have onWall (t) (z : (wall A).obj t) :
      sq.lift.app t z.val = paint A v t z := congrFun (NatTrans.congr_app sq.fac_left t) z
  have ends (t) (x : P.obj t) (j) : sq.lift.app t (x,clock t j) = (v j).app t x := by
    let z : (wall A).obj t := ⟨(x,clock t j),Or.inr ⟨j,rfl⟩⟩
    exact (onWall t z).trans (paint_end A v t z (j := j) rfl)
  refine ⟨sq.lift ≫ p,fun t x => congrArg (p.app _) (ends t x 0),
    fun t x => congrArg (p.app _) (ends t x 1),?_⟩
  intro t x i
  let z : (wall A).obj t := ⟨(x.val,i),Or.inl x.property⟩
  exact congrArg (p.app t) ((onWall t z).trans
    ((paint_old A v hv t z x.property).trans (congrFun (NatTrans.congr_app l t) x)))

end GLCFoundations.FilteredField.Legs
