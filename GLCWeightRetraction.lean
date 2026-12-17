import GLCWeightDiagonal

/-! # Every Bousfield–Kan simplex is recovered exactly -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {k : Type u} [Field k] (T X : Ch k) {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {p q : ℕ}
variable (z : (BK.total T X) _⦋n⦌) (d : StringOf X p)
  {i i' : V.{u} p} {j j' : V.{u} n}


variable (l : vectors X) (a : (BK.flag X l) _⦋n⦌)

theorem diagonal_fromEnd :
    diagonalFamily T X (fromEnd T X z) l a = (embed (BK.coord T X l)).app (op ⦋n⦌)
      (((undo (piece T X l)).app (op ⦋n⦌)).hom (sample T X z l a)) := by
  apply Family.ext
  funext x
  apply NatTrans.ext
  funext t b
  let d := chain X l a
  change (BK.part T X (op (node X l a x)) (elt X l a x)).app t
    (Right.move (labelL T X d x) (labelR T X d (Span.flip x))
      ((grid T X z d (L n x) (R n (Span.flip x))).app t (mirror b))) = _
  rw [gridCross,cancel_move]
  exact mirrored_value T X z l a b

theorem oriented_fromEnd :
    oriented T X (fromEnd T X z) l a = sample T X z l a := by
  unfold oriented raw
  rw [diagonal_fromEnd]
  let v := piece T X l
  let x := sample T X z l a
  have h := congrFun (NatTrans.congr_app (Integration.embed_retract v) (op ⦋n⦌))
    (((undo v).app (op ⦋n⦌)).hom x)
  exact (congrArg ((orient v).app (op ⦋n⦌)).hom h).trans
    (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (NatTrans.congr_app (involution v) (op ⦋n⦌))) x)

theorem resize_fromEnd (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    (fiber T X).map θ.op (fromEnd T X z) = fromEnd T X ((BK.total T X).map θ.op z) :=
  (congrFun ((sectionMap T X).naturality θ.op) (ULift.up z)).symm

theorem to_from : toEnd T X (fromEnd T X z) = z := by
  apply BK.read_ext T X (P := BK.domain (BK.Idx X) (op ⦋n⦌))
  intro j
  change BK.get T X (toEnd T X (fromEnd T X z)) j = BK.get T X z j
  rw [get_toEnd]
  apply NatTrans.ext
  funext t b
  let θ : ⦋t.unop.len⦌ ⟶ ⦋n⦌ := b.2.down
  change oriented T X (n := t.unop.len) ((fiber T X).map θ.op (fromEnd T X z)) j b.1 = _
  rw [resize_fromEnd,oriented_fromEnd,sample,BK.get_map]
  change (BK.get T X z j).app t (b.1,ULift.up (𝟙 ⦋t.unop.len⦌ ≫ θ)) = _
  erw [Category.id_comp]
  rfl

theorem retraction : sectionMap T X ≫ compare T X = 𝟙 _ := by
  apply NatTrans.ext
  funext t z
  apply ULift.ext
  exact to_from T X (n := t.unop.len) z.down

def strictFamily : SSet.uliftFunctor.{u+1}.obj (BK.whole T X) ⟶ fiber T X :=
  SSet.uliftFunctor.{u+1}.map (BK.forward T X) ≫ sectionMap T X

theorem compare_strict :
    strictFamily T X ≫ compare T X = SSet.uliftFunctor.{u+1}.map (BK.forward T X) := by
  rw [strictFamily,Category.assoc,retraction,Category.comp_id]

end GLCFoundations.FieldStages.Weights
