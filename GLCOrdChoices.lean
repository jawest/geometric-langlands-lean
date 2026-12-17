import GLCOrdWall

/-! The indexing simplices with choices of mixed extensions form
a simplicial set over the indexing shape. The join calculation gives
inner horn lifting for its projection. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Ordinal
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly Cocones.Lifting
open SimplicialModule.Boundary
variable {n m l : ℕ} {s t : SimplexCategoryᵒᵖ} {S K E : SSet.{u}}
variable {d : K ⟶ S} {i : Fin (n+3)}

namespace Conditions
variable (R : Conditions K S m) (y : S _⦋m⦌)

def choices : (K ⊗ mixed S m : SSet).Subcomplex where
  obj t z := R.fits z.1 z.2 ∧ (apex S m).app t z.2 = y
  map := by
    intro t s φ z h
    exact ⟨R.stable _ _ _ h.1,(FunctorToTypes.naturality _ _ (apex S _) φ z.2).trans h.2⟩

def forget : (R.choices y : SSet) ⟶ K where
  app _ z := z.val.1
  naturality _ _ _ := rfl

def select : (R.choices y : SSet) ⟶ mixed S m where
  app _ z := z.val.2
  naturality _ _ _ := rfl

theorem inner : Inner (R.forget y) := by
  intro n i hi _ w x h
  let v := w.map (R.select y)
  have e (j : Kept i) : K.δ j.val x = (w.face j).val.1 := h j
  have a (j : Kept i) : R.fits (K.δ j.val x) (v.face j) := by
    rw [e]
    exact (w.face j).property.1
  obtain ⟨z,hz,f⟩ := R.fill hi v x a
  let j : Kept i := ⟨0,hi.ne⟩
  have u : (apex S m).app _ z = y := by
    refine (FunctorToTypes.naturality _ _ (apex S m) (SimplexCategory.δ j.val).op z).symm.trans ?_
    exact (congrArg ((apex S m).app _) (hz j)).trans (w.face j).property.2
  exact ⟨⟨(x,z),f,u⟩,fun k => Subtype.ext (Prod.ext (e k) (hz k)),rfl⟩

theorem extend (Q : Conditions naturals S m) (a : spine ⟶ mixed S m)
    (ha : a ≫ apex S m = fixed _ y)
    (h : ∀ t z, Q.fits (inclusion.app t z) (a.app t z)) :
    ∃ g : naturals ⟶ mixed S m, inclusion ≫ g = a ∧
      g ≫ apex S m = fixed _ y ∧ ∀ t z, Q.fits z (g.app t z) := by
  let f : spine ⟶ (Q.choices y : SSet) := {
    app t z := ⟨(inclusion.app t z,a.app t z),h _ _,congrFun (NatTrans.congr_app ha _) z⟩
    naturality := by
      intro r s φ
      funext z
      exact Subtype.ext (Prod.ext (congrFun (inclusion.naturality φ) z)
        (congrFun (a.naturality φ) z)) }
  obtain ⟨l,u,v⟩ := Ordinal.extend (b := 𝟙 _) (Q.inner y) f rfl
  refine ⟨l ≫ Q.select y,?_,?_,?_⟩
  · rw [← Category.assoc,u];rfl
  · apply NatTrans.ext
    funext t z
    exact (l.app t z).property.2
  intro t z
  have e : (l.app t z).val.1 = z := congrFun (NatTrans.congr_app v _) z
  have g := (l.app t z).property.1
  rw [e] at g
  exact g

end Conditions

end GLCFoundations.FieldStages.Weights.Telescope.Ordinal
