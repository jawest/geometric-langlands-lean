import GLCOverlapChart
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
namespace Chart
variable {C : Set (Chart m α)} {U : K.Subcomplex}
variable (cov : ∀ s (z : K.obj s), z ∈ U.obj s → ∃ v ∈ C, z ∈ v.dom.obj s)
    (agr : ∀ v ∈ C, ∀ w ∈ C, v.Agree w)

def combine : P ⟶ Out (seen U b) (seen U y) where
  app t x := ⟨assemble cov agr t x,by
    constructor
    · apply ConeData.ext (α.app t x).property.1
      apply NatTrans.ext
      funext s z
      obtain ⟨v,h,k⟩ := cov s z.val z.property
      change (reindex S (Right.initial _)).app s (cell cov t x s z) = _
      rw [cell_eq cov agr t x s z v h k]
      exact congrFun (NatTrans.congr_app
        (congrArg ConeData.cells (v.val.app t x).property.1) s) ⟨z.val,k⟩
    apply ConeData.ext (α.app t x).property.2
    apply NatTrans.ext
    funext s z
    obtain ⟨v,h,k⟩ := cov s z.val z.property
    change (reindex S (tip _)).app s (cell cov t x s z) = _
    rw [cell_eq cov agr t x s z v h k]
    exact congrFun (NatTrans.congr_app
      (congrArg ConeData.cells (v.val.app t x).property.2) s) ⟨z.val,k⟩⟩
  naturality := by
    intro t l φ
    funext x
    apply Subtype.ext
    apply ConeData.ext (congrArg Subtype.val (congrFun (α.naturality φ) x))
    apply NatTrans.ext
    funext s z
    obtain ⟨v,h,k⟩ := cov s z.val z.property
    change cell cov l (P.map φ x) s z =
      (reindex S (extend (arr φ.unop))).app s (cell cov t x s z)
    rw [cell_eq cov agr _ _ s z v h k,cell_eq cov agr _ _ s z v h k]
    exact congrArg (fun a : (Out (seen v.dom b) (seen v.dom y)).obj l =>
      a.val.cells.app s ⟨z.val,k⟩) (congrFun (v.val.naturality φ) x)

def join (r : A.ι ≫ α = m ≫ Maps.act (target d) b y) : Chart m α where
  dom := U
  val := combine cov agr
  tipEq _ _ := rfl
  rel := by
    apply NatTrans.ext
    funext t x
    apply Subtype.ext
    apply ConeData.ext (congrArg Subtype.val (congrFun (NatTrans.congr_app r t) x))
    apply NatTrans.ext
    funext s z
    obtain ⟨v,h,k⟩ := cov s z.val z.property
    refine (cell_eq cov agr t x.val s z v h k).trans ?_
    exact congrArg (fun a : (Out (seen v.dom b) (seen v.dom y)).obj t =>
      a.val.cells.app s ⟨z.val,k⟩) (congrFun (NatTrans.congr_app v.rel t) x)

theorem below (r : A.ι ≫ α = m ≫ Maps.act (target d) b y)
    {v : Chart m α} (h : v ∈ C) (k : v.dom ≤ U) : v ≤ join cov agr r :=
  ⟨k,fun t x s z a l => (cell_eq cov agr t x s ⟨z,l⟩ v h a).symm⟩

end Chart

end GLCFoundations.FilteredField.Overlap
