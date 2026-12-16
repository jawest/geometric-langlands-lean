import GLCAssemblePushout

/-! # Adjoining one missing simplex is an actual boundary pushout

The simplex may have identified faces. Outside the old subcomplex
the parameter is recovered by sections of its surjective ordinal map.
-/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {n m : ℕ} {X Y B S P T : SSet.{u}}

open scoped Classical
open Cylinder (Cell)
open Cylinder.Part (enlarge)
variable {K : SSet.{u}} {A : K.Subcomplex} {t : SimplexCategoryᵒᵖ}

namespace Adjoin
variable (c : Cell A n)

def old : (A : SSet) ⟶ (enlarge c : SSet) :=
  Subpresheaf.homOfLe (fun _ _ h => .inl h)

def cell : Δ[n] ⟶ (enlarge c : SSet) where
  app t x := ⟨c.atMap x.down,.inr ⟨_,rfl⟩⟩
  naturality r t φ := by
    funext x
    exact Subtype.ext (c.restrict x.down φ).symm

def wall : (∂Δ[n] : SSet) ⟶ (A : SSet) where
  app t x := ⟨c.atMap x.val.down,by
    by_contra h
    exact x.property ((c.fresh _).mp h)⟩
  naturality r t φ := by
    funext x
    exact Subtype.ext (c.restrict x.val.down φ).symm

variable (d : PushoutCocone (wall c) (∂Δ[n]).ι)

theorem cover (z : (enlarge c).obj t) (h : z.val ∉ A.obj t) :
    ∃ θ : t.unop ⟶ ⦋n⦌, c.atMap θ = z.val := z.property.resolve_left h

def value (z : (enlarge c).obj t) : d.pt.obj t :=
  if h : z.val ∈ A.obj t then d.inl.app t ⟨_,h⟩
  else d.inr.app t (ULift.up (cover c z h).choose)

theorem left (z : (enlarge c).obj t) (h : z.val ∈ A.obj t) :
    value c d z = d.inl.app t ⟨_,h⟩ := dif_pos h

theorem right (z : (enlarge c).obj t) (θ : t.unop ⟶ ⦋n⦌) (e : c.atMap θ = z.val) :
    value c d z = d.inr.app t (ULift.up θ) := by
  obtain ⟨z,hz⟩ := z
  change c.atMap θ = z at e
  subst z
  unfold value
  split
  next h =>
    let x : (∂Δ[n] : SSet.{u}).obj t := ⟨ULift.up θ,fun s => (c.fresh _).mpr s h⟩
    exact congrFun (NatTrans.congr_app d.condition _) x
  next h =>
    exact congrArg (fun g : t.unop ⟶ ⦋n⦌ => d.inr.app t (ULift.up g))
      (c.unique h (cover c ⟨_,hz⟩ h).choose_spec.symm).symm

def desc : (enlarge c : SSet) ⟶ d.pt where
  app _ := value c d
  naturality r t φ := by
    funext z
    let w := (enlarge c : SSet).map φ z
    change value c d w = d.pt.map φ (value c d z)
    by_cases h : z.val ∈ A.obj r
    · rw [left c d z h,left c d w (A.map φ h)]
      exact congrFun (d.inl.naturality φ) ⟨_,h⟩
    obtain ⟨θ,e⟩ := cover c z h
    have q : c.atMap (φ.unop ≫ θ) = w.val := (c.restrict θ φ).symm.trans (congrArg (K.map φ) e)
    rw [right c d z θ e,right c d w _ q]
    exact congrFun (d.inr.naturality φ) (ULift.up θ)

theorem pushout : IsPushout (wall c) (∂Δ[n]).ι (old c) (cell c) := by
  apply IsPushout.of_isColimit (PushoutCocone.IsColimit.mk (inl := old c) (inr := cell c)
    (f := wall c) (g := (∂Δ[n]).ι) rfl (desc c) ?_ ?_ ?_)
  · intro d
    apply NatTrans.ext
    funext t z
    exact left c d _ z.property
  · intro d
    apply NatTrans.ext
    funext t z
    exact right c d _ z.down rfl
  intro d m l r
  apply NatTrans.ext
  funext t z
  by_cases h : z.val ∈ A.obj t
  · exact (congrFun (NatTrans.congr_app l t) ⟨_,h⟩).trans (left c d z h).symm
  obtain ⟨θ,e⟩ := cover c z h
  have k : (cell c).app t (ULift.up θ) = z := Subtype.ext e
  exact (congrArg (m.app t) k.symm).trans
    ((congrFun (NatTrans.congr_app r t) (ULift.up θ)).trans (right c d z θ e).symm)

end Adjoin
end GLCFoundations.CoherentNerve.Cocones.Assembly
