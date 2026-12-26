import GLCFullFinalBlocks
import GLCFullFinalProductTest

/-! A coherent decoration which remembers every parallel endomorphism
of the rational line and restricts literally to the given diagram. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
  SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
namespace GLCFoundations.FullFinal.TerminalRow.Mixed
open CoherentNerve FieldStages.Weights
open scoped FieldStages.Weights ZeroObject
open Discard (constAt plus first_id left_zero)
open Check (value live endPt Factor Site step lastRow)
open Square.Rational (N)
open FiberCone.Cospan (line)
open FilteredField (shape interval)
open Test (Index)
attribute [local instance high] Preorder.smallCategory
variable {X Y : Ch ℚ} {t : SimplexCategoryᵒᵖ} {n : ℕ}

def choose (X : Ch ℚ) : (b : Bool) → SumData X (value b)
  | false => ⟨X ⊞ value false,biprod.inl,biprod.inr,biprod.fst,biprod.snd,
      biprod.inl_fst,biprod.inr_snd,biprod.inl_snd,biprod.inr_fst,biprod.total⟩
  | true => ⟨X,𝟙 X,0,𝟙 X,0,id_comp _,(isZero_zero (Ch ℚ)).eq_of_src _ _,
      comp_zero,zero_comp,by rw [comp_zero,add_zero,id_comp]⟩

theorem absent (x : (sHom X Y).obj t) (y : (sHom (value true) (value true)).obj t) :
    diag (choose X true) (choose Y true) x y = x := by
  change plus (pad (𝟙 X) x (𝟙 Y)) (pad (0 : X ⟶ value true) y (0 : value true ⟶ Y)) = x
  rw [pad,pad,left_zero,add0,first_id,last_id]


abbrev second (b : ComposableArrows Factor n) : N _⦋n⦌ :=
  strict (b ⋙ inducedFunctor value)

theorem onUnit {P : Ch ℚ} (U : SumData X P) (z : (𝟙_ SSet.{0}).obj t) :
    diag U U ((eId SSet X).app t z) ((eId SSet P).app t z) =
      (eId SSet U.obj).app t z := by
  have h := diag_id (t := t) U
  rw [constAt,constAt,constAt,eHomEquiv_id,eHomEquiv_id,eHomEquiv_id] at h
  exact h

def decorate (x : N _⦋n⦌) (b : ComposableArrows Factor n) : N _⦋n⦌ where
  obj i := (choose (x.obj i) (b.obj i.down)).obj
  map i j := {
    app s z := diag (choose (x.obj i) (b.obj i.down)) (choose (x.obj j) (b.obj j.down))
      ((x.map i j).app s z) (((second b).map i j).app s z)
    naturality := by
      intro r s θ
      funext z
      exact (congrArg₂ (diag (choose (x.obj i) (b.obj i.down))
        (choose (x.obj j) (b.obj j.down)) (t := s))
        (congrFun ((x.map i j).naturality θ) z)
        (congrFun (((second b).map i j).naturality θ) z)).trans (diag_map _ _ _ _ θ).symm }
  map_id i := by
    apply NatTrans.ext
    funext s z
    exact (congrArg₂ (diag (choose (x.obj i) (b.obj i.down))
      (choose (x.obj i) (b.obj i.down)) (t := s))
      (congrFun (NatTrans.congr_app (x.map_id i) s) z)
      (congrFun (NatTrans.congr_app ((second b).map_id i) s) z)).trans (onUnit _ z)
  map_comp i j k := by
    apply NatTrans.ext
    funext s z
    refine (congrArg₂ (diag (choose (x.obj i) (b.obj i.down))
      (choose (x.obj k) (b.obj k.down)) (t := s))
      (congrFun (NatTrans.congr_app (x.map_comp i j k) s) z)
      (congrFun (NatTrans.congr_app ((second b).map_comp i j k) s) z)).trans ?_
    exact diag_comp _ (choose (x.obj j) (b.obj j.down)) _
      ((x.map i j).app s z.1) (((second b).map i j).app s z.1)
      ((x.map j k).app s z.2) (((second b).map j k).app s z.2)

def action : N ⊗ shape Factor ⟶ N where
  app t z := decorate (n := t.unop.len) z.1 z.2.down
  naturality := by
    intro r s θ
    funext z
    refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => ?_)
    rw [eqToHom_refl,Category.comp_id]
    rfl

variable (D : shape Index ⟶ N)

def inputs : shape Site ⟶ N ⊗ shape Factor where
  app s z := ((forget Index Factor ≫ D).app s z,ULift.up (z.down ⋙ CategoryTheory.Prod.snd _ _))
  naturality _ _ θ := funext (fun z =>
    Prod.ext (congrFun ((forget Index Factor ≫ D).naturality θ) z) rfl)

def enhanced := inputs D ≫ action

theorem erase : lastRow ≫ enhanced D = D := by
  apply NatTrans.ext
  funext t z
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => ?_)
  rw [eqToHom_refl,Category.comp_id]
  apply NatTrans.ext
  funext s a
  exact absent ((D.app t z).map i j |>.app s a)
    (((second (n := t.unop.len) (z.down ⋙ CategoryTheory.Prod.sectL Index endPt ⋙
      CategoryTheory.Prod.snd _ _)).map i j).app s a)

abbrev liveEdge (f : line ⟶ line) := ComposableArrows.mk₁ (show live ⟶ live from f)

private def straight : SimplicialThickening.Path (J := ULift.{0} (Fin 2)) (ULift.up 0) (ULift.up 1) where
  I := Set.univ
  left_le i _ := show (0 : Fin 2) ≤ (i : ULift (Fin 2)).down from Fin.zero_le _
  le_right i _ := show (i : ULift (Fin 2)).down ≤ (1 : Fin 2) from Fin.le_last _

private def read (x : N _⦋1⦌) :=
  (x.map (edgePoint 0) (edgePoint 1)).app (op ⦋0⦌) ((nerveEquiv _).symm straight)

theorem recover (x : N _⦋1⦌) (f : line ⟶ line) :
    pad (choose (x.obj (edgePoint 0)) false).j (read (decorate x (liveEdge f)))
      (choose (x.obj (edgePoint 1)) false).q = homEquiv' line line f :=
  right_read _ _ (read x) (homEquiv' line line f)

theorem faithful (x : N _⦋1⦌) {f g : line ⟶ line}
    (e : decorate x (liveEdge f) = decorate x (liveEdge g)) : f = g := by
  have he {a b : N _⦋1⦌} (h : a = b) : HEq (read a) (read b) := by subst b; rfl
  have r : read (decorate x (liveEdge f)) = read (decorate x (liveEdge g)) := eq_of_heq (he e)
  apply (homEquiv' line line).injective
  rw [← recover x,← recover x g,r]

variable {p q : Index} (u : p ⟶ q)

theorem onStep (f : line ⟶ line) : (enhanced D).app _ (interval (step u f)) =
    decorate (D.app _ (interval u)) (liveEdge f) := by
  have a : (forget Index Factor).app _ (interval (step u f)) = interval u := by
    refine ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl ?_)
    simp only [eqToHom_refl,id_comp,comp_id]
    rfl
  have b : (interval (step u f)).down ⋙ CategoryTheory.Prod.snd Index Factor = liveEdge f := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    simp only [eqToHom_refl,id_comp,comp_id]
    rfl
  change decorate (D.app _ ((forget Index Factor).app _ (interval (step u f))))
    ((interval (step u f)).down ⋙ CategoryTheory.Prod.snd Index Factor) = _
  rw [a,b]

theorem separates : Function.Injective (fun f : line ⟶ line =>
    (enhanced D).app _ (interval (step u f))) := by
  intro f g e
  dsimp only at e
  rw [onStep,onStep] at e
  exact faithful _ e

end GLCFoundations.FullFinal.TerminalRow.Mixed
