import GLCRelativeStageCone
import GLCSpaceBridgeFinite
import GLCSpaceBridgeProduct

/-! A finite simplicial parameter and its prescribed restriction can be
lifted together. The eventual equality test remembers the map by which
the boundary was transported. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits MonoidalCategory
open Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.RelativeStage
open scoped Classical
variable {J : Type u} [SmallCategory J] {F : J ⥤ SSet.{u}} {z : Cocone F}
  {K L X Y Z : SSet.{u}} {i : J}

open SpaceBridge (Cell smallProduct simplex)
variable [IsFiltered J]

theorem lift (h : IsColimit z) (lk : Finite (Cell L)) (kk : Finite (Cell K))
    (d : L ⟶ K) (g : L ⟶ F.obj i) (f : K ⟶ z.pt) (e : d ≫ f = g ≫ z.ι.app i) :
    ∃ r : Under i, ∃ x : K ⟶ F.obj r.right, d ≫ x = boundary g r ∧ x ≫ z.ι.app r.right = f := by
  obtain ⟨j,p,w,l,u⟩ := SpaceBridge.relative h lk kk d g f e.symm
  exact ⟨Under.mk p,w,l,u⟩

theorem together (h : IsColimit z) (kk : Finite (Cell K)) {r s : Under i}
    (x : K ⟶ F.obj r.right) (y : K ⟶ F.obj s.right) :
    x ≫ z.ι.app r.right = y ≫ z.ι.app s.right ↔
    ∃ t : Under i, ∃ (p : r ⟶ t) (q : s ⟶ t), x ≫ F.map p.right = y ≫ F.map q.right := by
  constructor
  · intro e
    obtain ⟨t,p,q,_⟩ := IsFilteredOrEmpty.cocone_objs r s
    have a : (x ≫ F.map p.right) ≫ z.ι.app t.right =
        (y ≫ F.map q.right) ≫ z.ι.app t.right := by
      rw [assoc,assoc]
      exact (congrArg (x ≫ ·) (z.w p.right)).trans
        (e.trans (congrArg (y ≫ ·) (z.w q.right)).symm)
    obtain ⟨j,u,v⟩ := SpaceBridge.eventual h kk _ _ a
    let l : t ⟶ Under.mk (t.hom ≫ u) := Under.homMk u rfl
    refine ⟨_,p ≫ l,q ≫ l,?_⟩
    change x ≫ F.map (p.right ≫ u) = y ≫ F.map (q.right ≫ u)
    simpa only [assoc,F.map_comp] using v
  rintro ⟨t,p,q,a⟩
  exact (congrArg (x ≫ ·) (z.w p.right)).symm.trans
    ((assoc _ _ _).symm.trans ((congrArg (· ≫ z.ι.app t.right) a).trans
      ((assoc _ _ _).trans (congrArg (y ≫ ·) (z.w q.right)))))

theorem lift_cell (h : IsColimit z) (lk : Finite (Cell L)) (kk : Finite (Cell K))
    (d : L ⟶ K) (g : L ⟶ F.obj i) (t : SimplexCategoryᵒᵖ)
    (x : Fill d (g ≫ z.ι.app i) t) :
    ∃ r : Under i, ∃ y : Fill d (boundary g r) t, ((cone d g z).ι.app r).app t y = x := by
  obtain ⟨r,y,v,w⟩ := lift h (smallProduct lk (simplex t.unop.len))
    (smallProduct kk (simplex t.unop.len)) (d ▷ cell t) (drop L t ≫ g) x.val
      (x.property.trans (assoc _ _ _).symm)
  refine ⟨r,⟨y,v.trans (assoc _ _ _)⟩,Subtype.ext w⟩

theorem meet_cell (h : IsColimit z) (kk : Finite (Cell K))
    (d : L ⟶ K) (g : L ⟶ F.obj i) (t : SimplexCategoryᵒᵖ)
    {r s : Under i} (x : Fill d (boundary g r) t) (y : Fill d (boundary g s) t) :
    ((cone d g z).ι.app r).app t x = ((cone d g z).ι.app s).app t y ↔
    ∃ u : Under i, ∃ (p : r ⟶ u) (q : s ⟶ u),
      ((stages d g).map p).app t x = ((stages d g).map q).app t y := by
  have e := together h (smallProduct kk (simplex t.unop.len)) (r:=r) (s:=s) x.val y.val
  constructor
  · intro a
    obtain ⟨u,p,q,v⟩ := e.mp (congrArg Subtype.val a)
    exact ⟨u,p,q,Subtype.ext v⟩
  rintro ⟨u,p,q,v⟩
  exact Subtype.ext (e.mpr ⟨u,p,q,congrArg Subtype.val v⟩)

end GLCFoundations.FilteredField.RelativeStage
