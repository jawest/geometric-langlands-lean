import GLCStairsCap
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
universe u
namespace GLCFoundations.Stairs
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly Assembly.Union Tower
open FilteredField
open FieldStages.Weights.Telescope (naturals inclusion generator spine_ext assemble_gen)
variable {K S : SSet.{u+1}} {n m : ℕ}

variable {J : Type u} [SmallCategory J] [IsFiltered J] [CountableCategory J]
open Ladder.Window
open ChartColimit (conjugate Normal fold fold_front fold_tip)

theorem adjust (r : ℕ) {x y : J × ℕ} (e : x = y)
    (a : Inside r x) (b : Inside r y) : eqToHom e ≫ toTop r b = toTop r a := by
  subst y
  exact id_comp _

theorem last_ext (r : ℕ) (x y : (layer J r : SSet) _⦋n+1⦌)
    (p : (layer J r : SSet).map (Right.initial n).op x =
      (layer J r : SSet).map (Right.initial n).op y)
    (l : (layer J r : SSet).map (Right.tip n).op x = (cap J r).top)
    (b : (layer J r : SSet).map (Right.tip n).op y = (cap J r).top) : x = y := by
  let X := x.val.down
  let Y := y.val.down
  have t : X.obj (Fin.last _) = top J r := congrArg (fun z => z.val.down.obj 0) l
  have a (i : Idx (n+1)) : X.obj i = Y.obj i := by
    induction i using Fin.lastCases with
    | last =>
      exact t.trans (congrArg (fun z => z.val.down.obj 0) b).symm
    | cast i => exact congrArg (fun z => z.val.down.obj i) p
  refine Subtype.ext (ULift.ext _ _ (CategoryTheory.Functor.ext a ?_))
  intro i j f
  induction j using Fin.lastCases with
  | last =>
    have q : IsIso (toTop r (x.property.1 (Fin.last _))) := by
      rw [toTop,dif_pos t]
      infer_instance
    apply (cancel_mono (toTop r (x.property.1 (Fin.last _)))).mp
    rw [(x.property.2 _ _ f).2 (x.property.1 i) (x.property.1 (Fin.last _)),assoc,assoc,
      adjust r (a (Fin.last _)).symm (y.property.1 (Fin.last _)) (x.property.1 (Fin.last _)),(y.property.2 _ _ f).2 (y.property.1 i) (y.property.1 (Fin.last _)),
      adjust r (a i) (x.property.1 i) (y.property.1 i)]
  | cast j =>
    induction i using Fin.lastCases with
    | last => exact (not_le_of_gt (Fin.castSucc_lt_last j) (leOfHom f)).elim
    | cast i =>
      let g := homOfLE (Fin.castSucc_le_castSucc_iff.mp (leOfHom f))
      exact conjugate (D:=Fin (n+1)) (C:=J × ℕ)
        (F:=(CategoryTheory.nerve (J × ℕ)).map (Right.initial n).op X)
        (G:=(CategoryTheory.nerve (J × ℕ)).map (Right.initial n).op Y)
        (congrArg (fun z => z.val.down) p) g (a i.castSucc) (a j.castSucc)

theorem normal (r : ℕ) : Normal (cap J r) := by
  let c := cap J r
  constructor
  · refine last_ext r _ _ ((c.head _).trans ?_) (c.tail _) ?_
    · change c.top = (layer J r : SSet).map (Right.initial 0).op _
      rw [show Right.initial 0 = SimplexCategory.δ (1 : Fin 2) from by ext i : 3;fin_cases i;rfl]
      exact (Fixed.reflexive _ _ 1).symm
    rw [show Right.tip 0 = SimplexCategory.δ (0 : Fin 2) from by ext i : 3;fin_cases i;rfl]
    exact Fixed.reflexive _ _ 0
  intro n a
  refine last_ext r _ _ ((c.head _).trans ?_) (c.tail _) ?_
  · rw [← FunctorToTypes.map_comp_apply,← op_comp,fold_front,op_id,FunctorToTypes.map_id_apply]
    rfl
  rw [← FunctorToTypes.map_comp_apply,← op_comp,fold_tip]
  exact c.tail a

end GLCFoundations.Stairs
