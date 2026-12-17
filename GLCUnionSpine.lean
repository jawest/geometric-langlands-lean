import GLCUnionGlued
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly.Union.Tower
open scoped Classical
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {S K X Y : SSet.{u}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}
variable (T : Tower K) (d : K ⟶ S)
namespace Steps
open Shell (source)
variable {T d} (F : Steps T d)
open FieldStages.Weights.Telescope (spine generator meeting assemble_gen spine_ext
  both_left both_right back_one)

abbrev p (i : ℕ) := target (T.part d i)
abbrev edgeAt (i : ℕ) := (p (T := T) (d := d) i).app _ (F.a i)

theorem meet (i : ℕ) : S.δ 0 (F.edgeAt i) = S.δ 1 (F.edgeAt (i+1)) :=
  (congrArg ConeData.tip (F.finish i)).trans (congrArg ConeData.tip (F.start (i+1))).symm

def seq := FieldStages.Weights.Telescope.assemble F.edgeAt F.meet

def panel (i : ℕ) : under F.seq ⟶ D (D S) where
  app _ q := q.cells.app (op ⦋1⦌) (generator i)
  naturality r s θ := by
    funext q
    change S.map (both (𝟙 ⦋1⦌) (Right.arr θ.unop)).op _ = _
    rw [both_succ 0,both_zero]
    rfl

variable {F}
abbrev raw (q : ConeData F.seq n) (i : ℕ) := (F.panel i).app (op ⦋n⦌) q
abbrev diag (q : ConeData F.seq n) (i : ℕ) :=
  (drop (D S)).app (op ⦋n⦌) (raw q i)

theorem boundary (v w : S _⦋n+2⦌) :
    (mixed S n).δ (0 : Fin 2) v = (mixed S n).δ (1 : Fin 2) w ↔
      S.δ 0 v = (drop (D S)).app (op ⦋n⦌) w := by
  change S.map (both (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋n⦌)).op v =
    S.map (both (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋n⦌)).op w ↔ _
  rw [both_left,both_right,Span.Under.seam_app]
  rfl

theorem overlap (q : ConeData F.seq n) (i) : S.δ 0 (raw q i) = diag q (i+1) := by
  apply (boundary _ _).mp
  refine (congrFun (q.cells.naturality (SimplexCategory.δ (0 : Fin 2)).op) (generator i)).symm.trans ?_
  refine (congrArg (q.cells.app (op ⦋0⦌)) (meeting i)).trans ?_
  exact congrFun (q.cells.naturality (SimplexCategory.δ (1 : Fin 2)).op) (generator (i+1))

theorem front_eq (q : ConeData F.seq n) (i) :
    S.map (Span.base n).op (raw q i) = F.edgeAt i :=
  (congrFun (NatTrans.congr_app q.base (op ⦋1⦌)) (generator i)).trans (assemble_gen _ _ i)

theorem raw_tail (q : ConeData F.seq n) (i) : S.map (Span.tailBlock n).op (raw q i) = q.tip := by
  rw [← back_one]
  exact congrFun (NatTrans.congr_app q.tail (op ⦋1⦌)) (generator i)

theorem detect {q r : ConeData F.seq n} (h : ∀ i, raw q i = raw r i) : q = r :=
  ConeData.ext ((raw_tail q 0).symm.trans
    ((congrArg _ (h 0)).trans (raw_tail r 0))) (spine_ext h)

abbrev projected (z : Witness F n) (i : ℕ) : S _⦋n+2⦌ := (z.tile i).tip

theorem projected_meet (z : Witness F n) (i) :
    (mixed S n).δ (0 : Fin 2) (projected z i) = (mixed S n).δ (1 : Fin 2) (projected z (i+1)) :=
  (boundary _ _).mpr (congrArg ConeData.tip (z.seam i))

def assemble (z : Witness F n) : ConeData F.seq n where
  tip := (F.toUnion.app (op ⦋n⦌) z).tip
  cells := FieldStages.Weights.Telescope.assemble (projected z) (projected_meet z)
  base := by
    apply spine_ext
    intro i
    unfold seq
    rw [NatTrans.comp_app,types_comp_apply,assemble_gen,assemble_gen]
    exact congrArg ConeData.tip ((first_edge _).symm.trans (z.front i))
  tail := by
    apply spine_ext
    intro i
    rw [NatTrans.comp_app,types_comp_apply,assemble_gen]
    change S.map (back 1 n).op (projected z i) = _
    rw [back_one,← Span.Under.tail_app]
    exact congrArg ConeData.tip (F.tail_eq z i).symm

theorem raw_assemble (z : Witness F n) (i) : raw (assemble z) i = projected z i :=
  assemble_gen _ (projected_meet z) _

variable (F)
def toSpine : F.bridge ⟶ under F.seq where
  app _ z := assemble z
  naturality s t θ := by
    funext z
    apply detect (n := t.unop.len)
    intro i
    refine (raw_assemble _ _).trans ?_
    exact (congrArg ((D (D S)).map θ) (raw_assemble z i).symm).trans
      (congrFun ((F.panel i).naturality θ) (assemble z)).symm

theorem same_tip : F.toSpine ≫ target F.seq = F.toUnion ≫ target d := rfl

end Steps
end GLCFoundations.CoherentNerve.Cocones.Assembly.Union.Tower
