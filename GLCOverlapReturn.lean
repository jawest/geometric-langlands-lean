import GLCOverlapFibration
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
variable {X Y S K L P : SSet.{u}} {n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {b q y : X _⦋0⦌} {e : X _⦋1⦌} {p : X ⟶ Y}
  {A : P.Subcomplex} {m : (A : SSet) ⟶ Right.space b y}
  {h : P ⟶ Right.space (p.app _ b) (p.app _ y)}

def includeRight (b y : X _⦋0⦌) : Right.space b y ⟶ Tail y where
  app _ z := ⟨z.val,z.property.2⟩
  naturality _ _ _ := rfl

def endpoint {e : X _⦋1⦌} (l : X.δ 0 e = b)
    (W : P ⊗ 𝕀 ⟶ Tail y) (hw : ∀ t x i, (start y).app t (W.app t (x,i)) = route e i) :
    P ⟶ Right.space b y where
  app t x := ⟨(W.app t (x,clock t 1)).val,(hw _ _ _).trans (route_end l),
    (W.app t (x,clock t 1)).property⟩
  naturality _ j φ := funext fun x => Subtype.ext
    (congrArg (fun a : (Tail y).obj j => a.val) (congrFun (W.naturality φ) (x,clock _ 1)))

/-- The starting family lives at q. The cylinder on A connects it to
the prescribed data at b. On the overlap, the whole cylinder must be
provided, with final value h. No family at b on the full chart occurs here. -/
def Match (p : X ⟶ Y) (e : X _⦋1⦌) (A : P.Subcomplex)
    (m : (A : SSet) ⟶ Right.space b y)
    (h : P ⟶ Right.space (p.app _ b) (p.app _ y))
    (N : P ⟶ Right.space q y) : Prop :=
  ∃ (F : (A : SSet) ⊗ 𝕀 ⟶ Tail y) (G : P ⊗ 𝕀 ⟶ Tail (p.app _ y)),
    (∀ t x i, (start y).app t (F.app t (x,i)) = route e i) ∧
    (∀ t (x : A.obj t), (F.app t (x,clock t 0)).val = (N.app t x.val).val) ∧
    (∀ t x, (F.app t (x,clock t 1)).val = (m.app t x).val) ∧
    (∀ t x i, (start _).app t (G.app t (x,i)) = p.app t (route e i)) ∧
    (∀ t x, (G.app t (x,clock t 0)).val = p.app _ (N.app t x).val) ∧
    (∀ t x, (G.app t (x,clock t 1)).val = (h.app t x).val) ∧
    ∀ t (x : A.obj t) i, (G.app t (x.val,i)).val = p.app _ (F.app t (x,i)).val

def Solved (p : X ⟶ Y) (A : P.Subcomplex) (m : (A : SSet) ⟶ Right.space b y)
    (h : P ⟶ Right.space (p.app _ b) (p.app _ y)) : Prop :=
  ∃ H : P ⟶ Right.space b y, A.ι ≫ H = m ∧ H ≫ Maps.act p b y = h

theorem restore (hp : BeforeLast p) (s : X.δ 1 e = q) (l : X.δ 0 e = b)
    {N : P ⟶ Right.space q y} (a : Match p e A m h N) : Solved p A m h := by
  obtain ⟨F,G,r,f₀,f₁,v,g₀,g₁,c⟩ := a
  let B : P ⊗ 𝕀 ⟶ (base p y : SSet) := {
    app t z := ⟨(route e z.2,G.app t z),(v t z.1 z.2).symm⟩
    naturality _ _ φ := funext fun z => Subtype.ext (Prod.ext
      (congrFun ((Cylinder.along P e).naturality φ) z) (congrFun (G.naturality φ) z)) }
  obtain ⟨W,w,_,fac⟩ := Cylinder.lift (joint_left hp y) A B
    (N ≫ includeRight q y) F
    (fun t x => Subtype.ext (Prod.ext ((N.app t x).property.1.trans (route_start s).symm)
      (Subtype.ext (g₀ t x).symm)))
    (fun t x i => Subtype.ext (Prod.ext (r t x i) (Subtype.ext (c t x i).symm)))
    (fun t x => Subtype.ext (f₀ t x))
  have eq (t) (x : P.obj t) i := congrFun (NatTrans.congr_app w t) (x,i)
  refine ⟨endpoint l W (fun t x i => congrArg
    (fun a : (base p y : SSet).obj t => a.val.1) (eq t x i)),?_,?_⟩
  · apply NatTrans.ext
    funext t x
    exact Subtype.ext ((congrArg Subtype.val (fac t x (clock t 1))).trans (f₁ t x))
  apply NatTrans.ext
  funext t x
  exact Subtype.ext ((congrArg (fun a : (base p y : SSet).obj t => a.val.2.val)
    (eq t x (clock t 1))).trans (g₁ t x))

end GLCFoundations.FilteredField.Overlap
