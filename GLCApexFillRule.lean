import GLCApexSplitTest
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
universe u
namespace GLCFoundations.ApexFill
open scoped Classical
open CoherentNerve CoherentNerve.Cocones FilteredField
open SpaceBridge (Out)
open Overlap (Chart seen cut)
open Matching (shrink)
open Neighborhood (Window)
open EndpointPath (I hold)
open PathExtension (endpoint)
open CoherentNerve.Span (clock)
open ChosenFiniteProducts (toUnit)
variable {K S P X Y : SSet.{u+1}} {d : K ⟶ S} {b y : ConeData d 0}
  {A : P.Subcomplex} {U V W : K.Subcomplex}

/-- All parameters at once. Remember the extension operation so that
choices at successive stages can agree on the nose. -/
structure Rule (X : SSet.{u+1}) where
  fill : ∀ {P : SSet.{u+1}} (A : P.Subcomplex), ((A : SSet) ⟶ X) → (P ⟶ X)
  fixed : ∀ {P : SSet.{u+1}} (A : P.Subcomplex) (m : (A : SSet) ⟶ X), A.ι ≫ fill A m = m

namespace Rule

def ofCovers (h : Assembly.Covers (toUnit X)) : Rule X where
  fill _ m := (Legs.lift_tip h (a:=m) ⟨toUnit _,rfl⟩).choose
  fixed _ m := (Legs.lift_tip h (a:=m) ⟨toUnit _,rfl⟩).choose_spec.1

def transport (r : Rule X) (i : X ≅ Y) : Rule Y where
  fill A m := r.fill A (m ≫ i.inv) ≫ i.hom
  fixed A m := by rw [← assoc,r.fixed,assoc,Iso.inv_hom_id,comp_id]

def Along (v : Rule X) (p : X ⟶ Y) (u : Rule Y) :=
  ∀ {P : SSet.{u+1}} (A : P.Subcomplex) (m : (A : SSet) ⟶ X),
    v.fill A m ≫ p = u.fill A (m ≫ p)

theorem relative (r : Rule X) (a : (A : SSet) ⟶ X) {F G : P ⟶ X}
    (l : A.ι ≫ F = a) (k : A.ι ≫ G = a) : Legs.OnBoundary A a F G := by
  let v : Fin 2 → (P ⟶ X) := Fin.cases F (fun _ => G)
  have hv (j) : A.ι ≫ v j = A.ι ≫ v 0 := by
    fin_cases j
    · rfl
    exact k.trans l.symm
  let w : (Legs.wall A : SSet) ⟶ X := {
    app := Legs.paint A v
    naturality := fun _ _ φ => funext (Legs.paint_natural A v hv φ) }
  let H := r.fill (Legs.wall A) w
  have wall (t) (z : (Legs.wall A).obj t) :
      H.app t z.val = Legs.paint A v t z := congrFun (NatTrans.congr_app (r.fixed _ w) t) z
  have ends (t) (x : P.obj t) (j) : H.app t (x,clock t j) = (v j).app t x := by
    let z : (Legs.wall A).obj t := ⟨(x,clock t j),Or.inr ⟨j,rfl⟩⟩
    exact (wall t z).trans (Legs.paint_end A v t z (j := j) rfl)
  refine ⟨H,fun t x => ends t x 0,fun t x => ends t x 1,?_⟩
  intro t x i
  let z : (Legs.wall A).obj t := ⟨(x.val,i),Or.inl x.property⟩
  exact (wall t z).trans ((Legs.paint_old A v hv t z x.property).trans
    (congrFun (NatTrans.congr_app l t) x))

/-- Adjust a solution upstairs by the old rule downstairs, while
fixing the whole prescribed parameter subcomplex. -/
theorem adjust (v : Rule X) (u : Rule Y) {p : X ⟶ Y} (hp : Cylinder.Left p)
    (m : (A : SSet) ⟶ X) :
    ∃ H : P ⟶ X, A.ι ≫ H = m ∧ H ≫ p = u.fill A (m ≫ p) := by
  obtain ⟨D,l,k,o⟩ := u.relative (m ≫ p)
    (show A.ι ≫ v.fill A m ≫ p = _ by rw [← assoc,v.fixed]) (u.fixed _ _)
  obtain ⟨H,w,_,e⟩ := Cylinder.lift hp A D (v.fill A m) (hold _ ≫ m)
    (fun t x => (l t x).symm) (fun t x i => (o t x i).symm)
    (fun t x => (congrFun (NatTrans.congr_app (v.fixed A m) t) x).symm)
  refine ⟨endpoint _ 1 ≫ H,?_,?_⟩
  · apply NatTrans.ext
    funext t x
    exact e t x (clock _ 1)
  apply NatTrans.ext
  funext t x
  exact (congrFun (NatTrans.congr_app w t) (x,clock t 1)).trans (k t x)

theorem lift (v : Rule X) (u : Rule Y) {p : X ⟶ Y} (hp : Cylinder.Left p) :
    ∃ r : Rule X, Along r p u :=
  ⟨⟨fun _ m => (v.adjust u hp m).choose, fun _ m => (v.adjust u hp m).choose_spec.1⟩,
    fun _ m => (v.adjust u hp m).choose_spec.2⟩

end Rule

end GLCFoundations.ApexFill
