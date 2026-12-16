import GLCAssembleContract

/-! # Mixed simplices solving a horn on the varying cocone tip -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {n m : ℕ} {X Y B S P T : SSet.{u}}

open MonoidalCategory
open Cylinder (Cell)
open Lifting (Horn Kept)
variable {K : SSet.{u}} {d : K ⟶ S} {i : Fin (n+2)}
namespace Target
variable (w : Horn (under d) i) (y : S _⦋n+1⦌)

def choices : (K ⊗ mixed S (n+1) : SSet).Subcomplex where
  obj t z := (diagram S (n+1)).app _ z.2 = d.app _ z.1 ∧
    (apex S (n+1)).app _ z.2 = y ∧
    ∀ j : Kept i, (reindex S (SimplexCategory.δ j.val)).app _ z.2 = (w.face j).cells.app t z.1
  map := by
    intro t s φ z h
    obtain ⟨h₁,h₂,h₃⟩ := h
    refine ⟨?_,?_,fun j => ?_⟩
    · exact (FunctorToTypes.naturality _ _ (diagram S _) φ z.2).trans
        ((congrArg (S.map φ) h₁).trans (FunctorToTypes.naturality _ _ d φ z.1).symm)
    · exact (FunctorToTypes.naturality _ _ (apex S _) φ z.2).trans h₂
    exact (FunctorToTypes.naturality _ _ (reindex S _) φ z.2).trans
      ((congrArg ((mixed S n).map φ) (h₃ j)).trans
        (FunctorToTypes.naturality _ _ (w.face j).cells φ z.1).symm)

def forget : (choices w y : SSet) ⟶ K where
  app _ z := z.val.1
  naturality _ _ _ := rfl

def select : (choices w y : SSet) ⟶ mixed S (n+1) where
  app _ z := z.val.2
  naturality _ _ _ := rfl

def ofChoice {L : SSet.{u}} (c : L ⟶ (choices w y : SSet)) (f : L ⟶ K)
    (e : c ≫ forget w y = f) : ConeData (f ≫ d) (n+1) where
  tip := y
  cells := c ≫ select w y
  base := by
    apply NatTrans.ext
    funext t x
    exact (c.app t x).property.1.trans (congrArg (d.app t) (congrFun (NatTrans.congr_app e t) x))
  tail := by
    apply NatTrans.ext
    funext t x
    exact (c.app t x).property.2.1

theorem choose_face {L : SSet.{u}} (c : L ⟶ (choices w y : SSet)) (f : L ⟶ K)
    (e : c ≫ forget w y = f) (h : (w.map (target d)).Matches y) :
    (w.map (restrict f rfl)).Matches (ofChoice w y c f e) := by
  intro j
  apply ConeData.ext
  · exact h j
  apply NatTrans.ext
  funext t x
  exact ((c.app t x).property.2.2 j).trans
    (congrArg ((w.face j).cells.app t) (congrFun (NatTrans.congr_app e t) x))

def ofCone {L : SSet.{u}} (f : L ⟶ K) (x : ConeData (f ≫ d) (n+1)) (e : x.tip = y)
    (h : (w.map (restrict f rfl)).Matches x) : L ⟶ (choices w y : SSet) where
  app t z := ⟨(f.app _ z,x.cells.app _ z),
    congrFun (NatTrans.congr_app x.base _) z,
    (congrFun (NatTrans.congr_app x.tail _) z).trans e,
    fun j => congrFun (NatTrans.congr_app (congrArg ConeData.cells (h j)) _) z⟩
  naturality r t φ := by
    funext z
    exact Subtype.ext (Prod.ext (congrFun (f.naturality φ) z) (congrFun (x.cells.naturality φ) z))

end Target
end GLCFoundations.CoherentNerve.Cocones.Assembly
