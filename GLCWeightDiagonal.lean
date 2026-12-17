import GLCWeightAssemble
/-! # Evaluation on mirrored paths recovers the original weighted family -/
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


abbrev piece (j : vectors X) := mappingModule k (Outgoing.cell X j) T

theorem read_part (a : (cross i j).obj t) (l : atStage X d i) :
    (BK.part T X (op (atStage X d i)) l).app t (readEnd T X z d a) =
      ((undo (piece T X l.val)).app t).hom
        ((BK.get T X z l.val).app t
          (((BK.weight _).map (BK.toAtom X (op (atStage X d i)) l)).app t (descent X d a),time a)) := by
  let s := op (atStage X d i)
  let f := MappingFiber.restrict k T (leg (Outgoing.cell X) s.unop l)
  have h := NatTrans.congr_app (undo_map (M T X s.unop) f) t
  have e := congrFun (NatTrans.congr_app
    (BK.at_cell T X (P := BK.domain (BK.Idx X) (op ⦋n⦌)) z s l) t) (descent X d a,time a)
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h.symm)
    ((z.app s).app t (descent X d a,time a))).trans
      (congrArg ((undo (piece T X l.val)).app t).hom e)

variable (l : vectors X) (a : (BK.flag X l) _⦋n⦌) {x : V.{u} n}

theorem mirrored_flag (b : (Right.leg x).obj t) :
    ((BK.weight _).map (BK.toAtom X (op (node X l a x)) (elt X l a x))).app t
      (descent X (chain X l a) (i := x) (j := Span.flip x) (mirror b)) =
      (BK.flag X l).map (Span.turn (arr (cut b))).op a := by
  apply flag_ext X
  intro r
  change atStage X (chain X l a) (cuts (i := x) (j := Span.flip x) ((mirror b).obj r.rev)).1 = _
  rw [cuts_mirror]
  rfl

theorem mirrored_time (b : (Right.leg x).obj t) :
    time (i := x) (j := Span.flip x) (mirror b) =
      ULift.up (Span.turn (arr (cut b))) := by
  apply ULift.ext
  change (_ : t.unop ⟶ ⦋n⦌) = _
  ext r : 3
  change (cuts (i := x) (j := Span.flip x) ((mirror b).obj r.rev)).2.down = _
  rw [cuts_mirror]
  rfl

abbrev sample (z : (BK.total T X) _⦋n⦌) (l : vectors X) (a : (BK.flag X l) _⦋n⦌) :=
  (BK.get T X z l).app (op ⦋n⦌) (a,ULift.up (𝟙 ⦋n⦌))

theorem mirrored_value (b : (Right.leg x).obj t) :
    (BK.part T X (op (node X l a x)) (elt X l a x)).app t
      (readEnd T X z (chain X l a) (i := x) (j := Span.flip x) (mirror b)) =
      (BK.coord T X l).map (cut b).op
        (((undo (piece T X l)).app (op ⦋n⦌)).hom (sample T X z l a)) := by
  rw [read_part,mirrored_flag,mirrored_time]
  let θ := (Span.turn (arr (cut b))).op
  let f := BK.get T X z l
  have e := FunctorToTypes.naturality _ _ f θ (a,ULift.up (𝟙 ⦋n⦌))
  change f.app t ((BK.flag X l).map θ a,ULift.up (θ.unop ≫ 𝟙 ⦋n⦌)) = _ at e
  erw [Category.comp_id] at e
  have h := FunctorToTypes.naturality _ _ (underlyingMap (undo (piece T X l))) θ (sample T X z l a)
  change _ = (BK.coord T X l).map (Span.turn (Span.turn (arr (cut b)))).op _ at h
  rw [Span.turn_turn] at h
  exact (congrArg ((undo (piece T X l)).app t).hom e).trans h

end GLCFoundations.FieldStages.Weights
