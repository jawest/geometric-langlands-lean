import GLCWeightTest
/-! # Mixed path values in the fixed-target join fiber -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sweep
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {k : Type u} [Field k] (T X : Ch k) {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {p q l r : ℕ}
variable (c : (fiber T X) _⦋n⦌) (d : StringOf X p)
  {i i' : V.{u} p} {j j' : V.{u} n}

abbrev cell := c.val.cells.app (op ⦋p⦌) (ULift.up d)

theorem pureL : (ambient k).map (front p n).op (cell T X c d) = strict (d ⋙ stages X) :=
  congrFun (NatTrans.congr_app c.val.base (op ⦋p⦌)) (ULift.up d)

theorem pureR : (ambient k).map (back p n).op (cell T X c d) = peak T n :=
  (congrFun (NatTrans.congr_app c.val.tail (op ⦋p⦌)) (ULift.up d)).trans c.property

theorem src (i : V.{u} p) :
    (cell T X c d).obj (pt (L n i)) = stage X d i :=
  congrArg (fun z => z.obj (pt i)) (pureL T X c d)

theorem dst (j : V.{u} n) : (cell T X c d).obj (pt (R p j)) = T :=
  congrArg (fun z => z.obj (pt j)) (pureR T X c d)

def read (a : (cross i j).obj t) : (M T X (atStage X d i)).obj t :=
  Right.move (src T X c d i) (dst T X c d j)
    (((cell T X c d).map (pt (L n i)) (pt (R p j))).app t a)

theorem read_map (a : (cross i j).obj t) (θ : t ⟶ s) :
    read T X c d ((cross i j).map θ a) =
      ((M T X (atStage X d i)).map θ).hom (read T X c d a) :=
  (congrArg (Right.move (src T X c d i) (dst T X c d j))
    (congrFun (((cell T X c d).map (pt (L n i)) (pt (R p j))).naturality θ) a)).trans
      (move_map _ _ _ θ)

theorem read_section (z : (BK.total T X) _⦋n⦌) (a : (cross i j).obj t) :
    read T X (fromEnd T X z) d a = readEnd T X z d a := by
  change Right.move (labelL T X d i) (labelR T X d j)
    ((grid T X z d (L n i) (R p j)).app t a) = _
  rw [gridCross,cancel_move]

theorem cell_map (f : ⦋q⦌ ⟶ ⦋p⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) :
    cell T X ((fiber T X).map g.op c) (res X d f) = (ambient k).map (both f g).op (cell T X c d) := by
  have e := congrFun (c.val.cells.naturality f.op) (ULift.up d)
  change cell T X c (res X d f) = (ambient k).map (both f (𝟙 ⦋n⦌)).op (cell T X c d) at e
  change (ambient k).map (both (𝟙 ⦋q⦌) g).op (cell T X c (res X d f)) = _
  rw [e,← FunctorToTypes.map_comp_apply,← op_comp,both_comp,Category.id_comp,Category.comp_id]

theorem push_read {A : Ch k} {r s : ℕ} (θ : ⦋r⦌ ⟶ ⦋s⦌)
    {a : (ambient k) _⦋r⦌} {b : (ambient k) _⦋s⦌}
    (h : a = (ambient k).map θ.op b)
    {x y : V.{u} r} {x' y' : V.{u} s} (hx : act θ x = x') (hy : act θ y = y')
    (l : a.obj (pt x) = A) (r : a.obj (pt y) = T)
    (l' : b.obj (pt x') = A) (r' : b.obj (pt y') = T)
    (w : (paths x y).obj t) :
    Right.move l r ((a.map (pt x) (pt y)).app t w) =
    Right.move l' r' ((b.map (pt x') (pt y')).app t
      ((push (act θ) hx hy).app t w)) := by
  subst a x' y'
  rfl

theorem read_reindex (f : ⦋q⦌ ⟶ ⦋p⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) {x : V.{u} q} {y : V.{u} m}
    (a : (cross x y).obj t) :
    read T X ((fiber T X).map g.op c) (res X d f) a =
      read T X c d ((push (act (both f g)) (moveL f g x) (moveR f g y)).app t a) :=
  push_read T (both f g) (cell_map T X c d f g) (moveL f g x) (moveR f g y)
    (src T X _ _ _) (dst T X _ _ _) (src T X c d _) (dst T X c d _) a

end GLCFoundations.FieldStages.Weights.Sweep
