import GLCChartColimitTerminal
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ChartColimit
open CoherentNerve CoherentNerve.Cocones Assembly
open Span.Under (RightInitial)
open Cylinder (Witness)
open FilteredField
open Lifting (BeforeLast)
variable {S X Y K L : SSet.{u+1}} {k : Type u} [Field k]

open CategoryTheory.Limits
variable {C : Type u} [SmallCategory C] {n : ℕ} {b : C}

abbrev word (h : IsTerminal b) (a : (shape C) _⦋n⦌) : Patch C n :=
  ⟨a.down,b,fun _ => h.from _,fun _ _ _ => h.hom_ext _ _⟩

def cap (h : IsTerminal b) : EndCap (𝟙 (shape C)) where
  top := FilteredField.vertex b
  add a := ULift.up (word h a).word
  head a := ULift.ext _ _ (word h a).first
  tail a := ULift.ext _ _ (word h a).tip_eq
  pull f a := ULift.ext _ _ ((word h a).pull_word f)

theorem conjugate {D : Type} [SmallCategory D] {F G : D ⥤ C}
    (h : F = G) {i j : D} (f : i ⟶ j) (a : F.obj i = G.obj i) (b : F.obj j = G.obj j) :
    F.map f = eqToHom a ≫ G.map f ≫ eqToHom b.symm := by
  subst G
  simp

theorem terminal_ext (h : IsTerminal b) (x y : (shape C) _⦋n+1⦌)
    (p : (shape C).map (Right.initial n).op x = (shape C).map (Right.initial n).op y)
    (l : (shape C).map (Right.tip n).op x = FilteredField.vertex b)
    (r : (shape C).map (Right.tip n).op y = FilteredField.vertex b) : x = y := by
  have t : x.down.obj (Fin.last _) = b := congrArg (fun z => z.down.obj 0) l
  have a (i : Idx (n+1)) : x.down.obj i = y.down.obj i := by
    induction i using Fin.lastCases with
    | last => exact t.trans (congrArg (fun z => z.down.obj 0) r).symm
    | cast i => exact congrArg (fun z => z.down.obj i) p
  apply ULift.ext
  refine CategoryTheory.Functor.ext a ?_
  intro i j f
  induction j using Fin.lastCases with
  | last =>
    apply (cancel_mono (eqToHom t)).mp
    exact h.hom_ext _ _
  | cast j =>
    induction i using Fin.lastCases with
    | last => exact (not_le_of_gt (Fin.castSucc_lt_last j) (leOfHom f)).elim
    | cast i =>
      let g := homOfLE (Fin.castSucc_le_castSucc_iff.mp (leOfHom f))
      exact conjugate (D:=Fin (n+1)) (C:=C) (F:=(CategoryTheory.nerve C).map (Right.initial n).op x.down)
        (G:=(CategoryTheory.nerve C).map (Right.initial n).op y.down) (congrArg ULift.down p) g
        (a i.castSucc) (a j.castSucc)

theorem normal (h : IsTerminal b) : Normal (cap h) := by
  let c := cap h
  constructor
  · refine terminal_ext h _ _ ((c.head _).trans ?_) (c.tail _) ?_
    · change c.top = (shape C).map (Right.initial 0).op _
      rw [show Right.initial 0 = SimplexCategory.δ (1 : Fin 2) from by ext i : 3;fin_cases i;rfl]
      exact (Fixed.reflexive _ _ 1).symm
    rw [show Right.tip 0 = SimplexCategory.δ (0 : Fin 2) from by ext i : 3;fin_cases i;rfl]
    exact Fixed.reflexive _ _ 0
  intro n a
  refine terminal_ext h _ _ ((c.head _).trans ?_) (c.tail _) ?_
  · rw [← FunctorToTypes.map_comp_apply,← op_comp,fold_front,op_id,FunctorToTypes.map_id_apply]
    rfl
  rw [← FunctorToTypes.map_comp_apply,← op_comp,fold_tip]
  exact c.tail a

end GLCFoundations.ChartColimit
