import GLCOverlapExact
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
abbrev view (d : K ⟶ S) (U : K.Subcomplex) := restrict U.ι (d := d) rfl
abbrev seen (U : K.Subcomplex) (b : ConeData d 0) := (view d U).app _ b
abbrev cut (U : K.Subcomplex) (b y : ConeData d 0) := Maps.act (view d U) b y

/-- A partial right-space extension with the original source, a fixed apex
family, and the prescribed values on every parameter in A. -/
structure Chart {A : P.Subcomplex} (m : (A : SSet) ⟶ Out b y)
    (α : P ⟶ Right.space b.tip y.tip) where
  dom : K.Subcomplex
  val : P ⟶ Out (seen dom b) (seen dom y)
  tipEq : ∀ t x, (val.app t x).val.tip = (α.app t x).val
  rel : A.ι ≫ val = m ≫ cut dom b y

namespace Chart
variable (u v : Chart m α)

def Agree : Prop :=
  ∀ t (x : P.obj t) s (z : K.obj s) (h : z ∈ u.dom.obj s) (k : z ∈ v.dom.obj s),
    (u.val.app t x).val.cells.app s ⟨z,h⟩ = (v.val.app t x).val.cells.app s ⟨z,k⟩

theorem Agree.symm {u v : Chart m α} (e : u.Agree v) : v.Agree u :=
  fun t x s z a b => (e t x s z b a).symm

instance : Preorder (Chart m α) where
  le a c := a.dom ≤ c.dom ∧ a.Agree c
  le_refl _ := ⟨le_rfl,fun _ _ _ _ _ _ => rfl⟩
  le_trans _ _ _ i j := ⟨i.1.trans j.1,fun t x s z h k =>
    (i.2 t x s z h (i.1 s h)).trans (j.2 t x s z _ k)⟩

variable {C : Set (Chart m α)} {U : K.Subcomplex}
variable (cov : ∀ s (z : K.obj s), z ∈ U.obj s → ∃ v ∈ C, z ∈ v.dom.obj s)
    (agr : ∀ v ∈ C, ∀ w ∈ C, v.Agree w)

def cell (t) (x : P.obj t) (s) (z : U.obj s) : (mixed S (t.unop.len+1)).obj s :=
  let j := cov s z.val z.property
  (j.choose.val.app t x).val.cells.app s ⟨z.val,j.choose_spec.2⟩

include agr in
theorem cell_eq (t) (x : P.obj t) (s) (z : U.obj s) (v : Chart m α) (h : v ∈ C)
    (k : z.val ∈ v.dom.obj s) :
    cell cov t x s z = (v.val.app t x).val.cells.app s ⟨z.val,k⟩ :=
  agr _ (cov s z.val z.property).choose_spec.1 v h t x s z.val _ k

include agr in
def assemble (t) (x : P.obj t) : ConeData (U.ι ≫ d) (t.unop.len+1) where
  tip := (α.app t x).val
  cells := {
    app := cell cov t x
    naturality i j φ := by
      funext z
      obtain ⟨v,h,k⟩ := cov i z.val z.property
      change cell cov t x j ((U : SSet).map φ z) = (mixed S _).map φ (cell cov t x i z)
      rw [cell_eq cov agr t x j ((U : SSet).map φ z) v h (v.dom.map φ k),cell_eq cov agr t x _ z v h k]
      exact congrFun ((v.val.app t x).val.cells.naturality φ) ⟨z.val,k⟩ }
  base := by
    apply NatTrans.ext
    funext s z
    obtain ⟨v,h,k⟩ := cov s z.val z.property
    change (Cocones.diagram S _).app s (cell cov t x s z) = _
    rw [cell_eq cov agr t x _ z v h k]
    exact congrFun (NatTrans.congr_app (v.val.app t x).val.base s) ⟨z.val,k⟩
  tail := by
    apply NatTrans.ext
    funext s z
    obtain ⟨v,h,k⟩ := cov s z.val z.property
    change (Cocones.apex S _).app s (cell cov t x s z) = _
    rw [cell_eq cov agr t x _ z v h k]
    exact (congrFun (NatTrans.congr_app (v.val.app t x).val.tail s) ⟨z.val,k⟩).trans (v.tipEq t x)

end Chart

end GLCFoundations.FilteredField.Overlap
