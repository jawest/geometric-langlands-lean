import GLCDirectFinalLift
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 700000
noncomputable section
universe u
namespace GLCFoundations.DirectFinal
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly
open CoherentNerve.Span (reverse clock)
open EndpointPath (I hold)
open PathExtension (endpoint)
open FiniteSubcomplex.Envelope
open FilteredField
variable {K S T E : SSet.{u+1}} {A : T.Subcomplex} {B U V W : K.Subcomplex}
  {p : E ⟶ K} {t s : SimplexCategoryᵒᵖ}

variable {w : Rim p B U A}

def Sol.trim (v : Sol w V) (e : W ≤ V) : Sol w W where
  le := e.trans v.le
  val x h y := v.val x (e _ h) y
  nat φ x _ y := v.nat φ x _ y
  lies x _ y := v.lies x _ y
  fixed x _ y a := v.fixed x _ y a

def unionWall (B W V : K.Subcomplex) (A : T.Subcomplex) :
    ((V : SSet) ⊗ T : SSet).Subcomplex where
  obj t z := z.1.val ∈ W.obj t ∨ z.1.val ∈ B.obj t ∨ z.2 ∈ A.obj t
  map φ _ h := h.imp (fun i => W.map φ i)
    (fun r => r.imp (fun i => B.map φ i) (fun i => A.map φ i))

/-- Rectify a solution on V to agree with the given one on W, keeping the
    original parameter boundary and all prescribed simplices stationary. -/
theorem adjust (hp : Cylinder.Left p) (g : Good B W) (l : W ≤ V)
    (v : Sol w V) (a : Sol w W) :
    ∃ z : Sol w V, ∀ t x (h : x ∈ W.obj t) y, z.val x (l t h) y = a.val x h y := by
  let j : Fin 2 → Sol w W := Fin.cases (v.trim l) (fun _ => a)
  obtain ⟨H,d,e,r⟩ := path hp g j
  let M := (V : SSet) ⊗ T
  let F : M ⟶ E := { app _ z := v.val z.1.val z.1.property z.2
                     naturality := fun _ _ φ => funext fun _ => v.nat φ _ _ _ }
  let D := unionWall B W V A
  let f (t) (x : D.obj t) (i : I.obj t) := if h : x.val.1.val ∈ W.obj t then
    H.app t (⟨x.val.1.val,h⟩,x.val.2,i) else F.app t x.val
  have old t (x : D.obj t) i (h : x.val.1.val ∈ W.obj t) :
      f t x i = H.app t (⟨x.val.1.val,h⟩,x.val.2,i) := dif_pos h
  have edge t (x : D.obj t) i (b : x.val.1.val ∈ B.obj t ∨ x.val.2 ∈ A.obj t) :
      f t x i = F.app t x.val := by
    unfold f
    split
    · exact (r _ _ _ _ b).trans (v.fixed _ _ _ b).symm
    rfl
  let G : (D : SSet) ⊗ I ⟶ E := {
    app t z := f t z.1 z.2
    naturality := by
      intro t s φ
      funext z
      rcases z.1.property with h|h
      · exact (old s ((D : SSet).map φ z.1) (I.map φ z.2) (W.map φ h)).trans ((congrFun (H.naturality φ)
          (⟨z.1.val.1.val,h⟩,z.1.val.2,z.2)).trans (congrArg (E.map φ) (old _ z.1 z.2 h).symm))
      exact (edge s ((D : SSet).map φ z.1) (I.map φ z.2) (h.imp (fun i => B.map φ i) (fun i => A.map φ i))).trans
        ((congrFun (F.naturality φ) z.1.val).trans (congrArg (E.map φ) (edge _ z.1 z.2 h).symm)) }
  let b : M ⊗ I ⟶ K := {app _ z := z.1.1.val,
                         naturality _ _ _ := rfl}
  obtain ⟨L,m,_,n⟩ := Cylinder.lift hp D b F G (fun _ _ => v.lies _ _ _) (by
    intro t x i
    change p.app t (f t x i) = x.val.1.val
    rcases x.property with h|h
    · rw [old _ x _ h]; exact d _ _ _ _
    rw [edge _ x _ h];exact v.lies _ _ _) (by
    intro t x
    rcases x.property with h|h
    · exact (old _ x _ h).trans (e _ _ _ 0)
    exact edge _ x _ h)
  let Z := endpoint M 1 ≫ L
  refine ⟨⟨v.le,fun {t} x h y => Z.app t (⟨x,h⟩,y),?_,?_,?_⟩,?_⟩
  · intro t s φ x h y
    exact congrFun (Z.naturality φ) (⟨x,h⟩,y)
  · intro t x h y
    exact congrFun (NatTrans.congr_app m t) ((⟨x,h⟩,y),clock t 1)
  · intro t x h y i
    let z : D.obj t := ⟨(⟨x,h⟩,y),.inr i⟩
    exact (n t z _).trans ((edge _ z _ i).trans (v.fixed _ _ _ i))
  intro t x h y
  let z : D.obj t := ⟨(⟨x,l _ h⟩,y),.inl h⟩
  exact (n t z _).trans ((old _ z _ h).trans (e _ _ _ 1))

end GLCFoundations.DirectFinal
