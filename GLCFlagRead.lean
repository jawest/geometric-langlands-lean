import GLCFlagGrid
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
variable {p q m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} n}

variable {J : Type u} {D : Finset J ⥤ Kan.{u}} {X Y Z : Kan.{u}}
variable {a : nerve.{u} _⦋n⦌} {b : nerve.{u} _⦋m⦌}
variable {P Q : SSet.{u}} {d : ComposableArrows (Finset J) p}

abbrev raw (c : Data D n) (d : Word J p) := c.cells.app (op ⦋p⦌) (ULift.up d)
variable (c : Data D n) (d : Word J p)
theorem pureL : nerve.map (front p n).op (raw c d) = strict (d ⋙ D) :=
  congrFun (NatTrans.congr_app c.base (op ⦋p⦌)) (ULift.up d)
theorem pureR : nerve.map (back p n).op (raw c d) = c.tip :=
  congrFun (NatTrans.congr_app c.tail (op ⦋p⦌)) (ULift.up d)

theorem src (i : V.{u} p) : (raw c d).obj (pt (L n i)) = atD D d i :=
  congrArg (fun z => z.obj (pt i)) (pureL c d)
theorem dst (j : V.{u} n) : (raw c d).obj (pt (R p j)) = Bridge.atPt c.tip j :=
  congrArg (fun z => z.obj (pt j)) (pureR c d)

abbrev read (i : V.{u} p) (j : V.{u} n) : Right.leg i ⊗ link j ⟶
    sHom (atD D d i) (Bridge.atPt c.tip j) :=
  (splitIso i j).inv ≫ (raw c d).map _ _ ≫ relabel (src c d i) (dst c d j)

theorem read_apply (u : (Right.leg i).obj t) (v : (link j).obj t) :
    (read c d i j).app t (u,v) = Right.move (src c d i) (dst c d j)
      (((raw c d).map _ _).app t (splice u v)) := rfl

theorem read_pre (x : (paths i' i).obj t) (u : (Right.leg i).obj t) (v : (link j).obj t) :
    (read c d i' j).app t (Right.join (before x) u,v) =
      (Bridge.pre (arrow D d x) _).app t ((read c d i j).app t (u,v)) := by
  have l : Right.move (src c d i') (src c d i) (((raw c d).map _ _).app t (lo n x)) =
      (eHomEquiv SSet (arrow D d x)).app t PUnit.unit :=
    Span.same_val (x := i') (y := i) (pureL c d) _ _ rfl rfl x
  have h := congrFun (NatTrans.congr_app ((raw c d).map_comp (pt (L n i')) (pt (L n i))
    (pt (R p j))) t) (lo n x,splice u v)
  change ((raw c d).map _ _).app t (Right.join (lo n x) (splice u v)) =
    (sHomComp _ _ _).app t (((raw c d).map _ _).app t (lo n x),((raw c d).map _ _).app t (splice u v)) at h
  erw [read_apply,← splice_pre,h,move_comp _ (src c d i),l,← Bridge.precomp]
  rfl

theorem read_post (u : (Right.leg i).obj t) (v : (link j).obj t) (x : (paths j j').obj t) :
    (read c d i j').app t (u,Right.join v (upPath x)) =
      (sHomComp _ _ _).app t ((read c d i j).app t (u,v),(c.tip.map _ _).app t x) := by
  have l : Right.move (dst c d j) (dst c d j') (((raw c d).map _ _).app t (hi p x)) =
      (c.tip.map _ _).app t x :=
    Span.same_val (x := j) (y := j') (pureR c d) _ _ rfl rfl x
  have h := congrFun (NatTrans.congr_app ((raw c d).map_comp (pt (L n i)) (pt (R p j))
    (pt (R p j'))) t) (splice u v,hi p x)
  change ((raw c d).map _ _).app t (Right.join (splice u v) (hi p x)) =
    (sHomComp _ _ _).app t (((raw c d).map _ _).app t (splice u v),((raw c d).map _ _).app t (hi p x)) at h
  erw [read_apply,← splice_post,h,move_comp _ (dst c d j),l]
  rfl

end GLCFoundations.Spaces.Subsets
