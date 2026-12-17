import GLCLayerCells
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly.Layer
open scoped Classical
variable {J : Type u} {S X Y K : SSet.{u+1}} {A : K.Subcomplex}
  {n m : ℕ} {t s : SimplexCategoryᵒᵖ}
namespace Cells
variable (c : Cells A n J)

def next : K.Subcomplex where
  obj t x := x ∈ A.obj t ∨ ∃ j, ∃ θ : t.unop ⟶ ⦋n⦌, c.image j θ = x
  map φ _ h := by
    rcases h with h|⟨j,θ,e⟩
    · exact .inl (A.map φ h)
    exact .inr ⟨j,_,(c.pull j θ φ).symm.trans (congrArg _ e)⟩

theorem includes : A ≤ c.next := fun _ _ h => .inl h

def old : (A : SSet) ⟶ (c.next : SSet) := Subpresheaf.homOfLe c.includes

def cells : copies J Δ[n] ⟶ (c.next : SSet) where
  app _ z := ⟨c.image z.1 z.2.down,.inr ⟨_,_,rfl⟩⟩
  naturality _ _ φ := by funext z;exact Subtype.ext (c.pull _ _ φ).symm

def wall : copies J ∂Δ[n] ⟶ (A : SSet) where
  app _ z := ⟨c.image z.1 z.2.val.down,c.boundary _ _ z.2.property⟩
  naturality _ _ φ := by funext z;exact Subtype.ext (c.pull _ _ φ).symm

abbrev rim (J : Type u) (n : ℕ) := repeatMap J (∂Δ[n]).ι

variable (d : PushoutCocone c.wall (rim J n))

theorem cover (z : c.next.obj t) (h : z.val ∉ A.obj t) :
    ∃ j, ∃ θ : t.unop ⟶ ⦋n⦌, c.image j θ = z.val := z.property.resolve_left h

def value (z : c.next.obj t) : d.pt.obj t :=
  if h : z.val ∈ A.obj t then d.inl.app t ⟨_,h⟩ else
    d.inr.app t ((c.cover z h).choose,ULift.up (c.cover z h).choose_spec.choose)

theorem left (z : c.next.obj t) (h : z.val ∈ A.obj t) :
    c.value d z = d.inl.app t ⟨_,h⟩ := dif_pos h

theorem right (z : c.next.obj t) (j : J) (θ : t.unop ⟶ ⦋n⦌) (e : c.image j θ = z.val) :
    c.value d z = d.inr.app t (j,ULift.up θ) := by
  obtain ⟨z,hz⟩ := z
  change c.image j θ = z at e
  subst z
  unfold value
  split
  next h =>
    let x : (∂Δ[n] : SSet.{u+1}).obj t := ⟨ULift.up θ,fun s => (c.fresh j θ).mpr s h⟩
    exact congrFun (NatTrans.congr_app d.condition _) (j,x)
  next h =>
    have u := c.unique h (c.cover ⟨_,hz⟩ h).choose_spec.choose_spec.symm
    exact congrArg (d.inr.app t) (Prod.ext u.1.symm (ULift.ext _ _ u.2.symm))

def desc : (c.next : SSet) ⟶ d.pt where
  app _ := c.value d
  naturality r t φ := by
    funext z
    let w := (c.next : SSet).map φ z
    change c.value d w = d.pt.map φ (c.value d z)
    by_cases h : z.val ∈ A.obj r
    · rw [c.left d z h,c.left d w (A.map φ h)]
      exact congrFun (d.inl.naturality φ) ⟨_,h⟩
    obtain ⟨j,θ,e⟩ := c.cover z h
    have q : c.image j (φ.unop ≫ θ) = w.val := (c.pull j θ φ).symm.trans (congrArg (K.map φ) e)
    rw [c.right d z j θ e,c.right d w _ _ q]
    exact congrFun (d.inr.naturality φ) (j,ULift.up θ)

theorem pushout : IsPushout c.wall (rim J n) c.old c.cells := by
  apply IsPushout.of_isColimit (PushoutCocone.IsColimit.mk (inl := c.old) (inr := c.cells)
    (f := c.wall) (g := rim J n) rfl c.desc ?_ ?_ ?_)
  · intro d
    apply NatTrans.ext
    funext t z
    exact c.left d _ z.property
  · intro d
    apply NatTrans.ext
    funext t z
    exact c.right d _ z.1 z.2.down rfl
  intro d m l r
  apply NatTrans.ext
  funext t z
  by_cases h : z.val ∈ A.obj t
  · exact (congrFun (NatTrans.congr_app l t) ⟨_,h⟩).trans (c.left d z h).symm
  obtain ⟨j,θ,e⟩ := c.cover z h
  have k : c.cells.app t (j,ULift.up θ) = z := Subtype.ext e
  exact (congrArg (m.app t) k.symm).trans
    ((congrFun (NatTrans.congr_app r t) (j,ULift.up θ)).trans (c.right d z j θ e).symm)

end Cells

end GLCFoundations.CoherentNerve.Cocones.Assembly.Layer
