import GLCCappedProduct
import GLCChartColimitIndex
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

open Span.Under (D Dmap drop)
open SpaceBridge (prepend parameter lead)
open ChartColimit (Normal terminal_colimit)

abbrev adjoin {d : K ⟶ S} (c : EndCap (𝟙 K)) :
    under d ⟶ D (under d) where
  app t x := prepend c (n:=t.unop.len) x
  naturality _ _ θ := funext fun x => parameter c x (Right.arr θ.unop)

theorem erase {d : K ⟶ S} (c : EndCap (𝟙 K)) (x : ConeData d n) :
    (under d).δ 0 ((adjoin c).app (op ⦋n⦌) x) = x :=
  congrFun (NatTrans.congr_app (SpaceBridge.lift_out c d) (op ⦋n⦌)) x

theorem begin_at {d : K ⟶ S} (c : EndCap (𝟙 K)) (x : ConeData d n) :
    Shell.source (under d) n ((adjoin c).app (op ⦋n⦌) x) = c.baseCone d := by
  change ConeData.pull (SimplexCategory.const ⦋0⦌ ⦋n+1⦌ 0) _ = _
  rw [show SimplexCategory.const ⦋0⦌ ⦋n+1⦌ 0 = front 0 n by ext i : 3;fin_cases i;rfl]
  exact lead _ _

variable {T : Tower K} (c : ∀ i, EndCap (𝟙 (T.dom i : SSet)))
  (h : ∀ i, Normal (c i)) (d : K ⟶ S)

def edge (i) := (adjoin (d:=T.part d i) (c i)).app (op ⦋0⦌)
  ((T.step d i).app _ ((c (i+1)).baseCone (T.part d (i+1))))

variable [SSet.Quasicategory S]

def series : Steps T d where
  x i := (c i).baseCone (T.part d i)
  initial i := terminal_colimit (h i) (T.part d i)
  a i := edge c d i
  start _ := (source_zero _).symm.trans (begin_at _ _)
  finish i := erase (c i) _

def pair (i : ℕ) : under d ⟶ D (D (T.U d i)) :=
  T.view d (i+1) ≫ adjoin (c (i+1)) ≫ Dmap (T.step d i) ≫ Dmap (adjoin (c i))

omit [SSet.Quasicategory S] in
theorem front_pair (i) (x : ConeData d n) :
    Shell.source (D (T.U d i)) n ((pair c d i).app (op ⦋n⦌) x) = edge c d i := by
  let v := (T.view d (i+1)).app (op ⦋n⦌) x
  let b := T.step d i ≫ adjoin (c i)
  change Shell.source (D (T.U d i)) n (b.app (op ⦋n+1⦌) ((adjoin (c (i+1))).app (op ⦋n⦌) v)) = _
  exact (source_map (n:=n) b ((adjoin (c (i+1))).app (op ⦋n⦌) v)).trans
    (congrArg (b.app (op ⦋0⦌)) (begin_at (c (i+1)) v))

omit [SSet.Quasicategory S] in
theorem left_pair (i) (x : ConeData d n) :
    (T.U d i).δ 0 ((pair c d i).app (op ⦋n⦌) x) =
    (T.step d i).app _ ((adjoin (c (i+1))).app (op ⦋n⦌)
      ((T.view d (i+1)).app (op ⦋n⦌) x)) := erase (c i) _

omit [SSet.Quasicategory S] in
theorem right_pair (i) (x : ConeData d n) :
    (drop (D (T.U d i))).app (op ⦋n⦌) ((pair c d i).app (op ⦋n⦌) x) =
    (adjoin (c i)).app (op ⦋n⦌) ((T.view d i).app (op ⦋n⦌) x) := by
  let v := (T.view d (i+1)).app (op ⦋n⦌) x
  let b := T.step d i ≫ adjoin (c i)
  let w := (adjoin (d:=T.part d (i+1)) (c (i+1))).app (op ⦋n⦌) v
  exact (congrFun (b.naturality (SimplexCategory.δ (0 : Fin (n+2))).op) w).symm.trans
    (congrArg (b.app _) (erase (c (i+1)) v))

def sectionMap : under d ⟶ (series c h d).bridge where
  app t x := {
    tile i := (pair c d i).app t x
    front i := front_pair c d i x
    seam i := (left_pair c d i x).trans
      (congrArg ((T.step d i).app _) (right_pair c d (i+1) x).symm) }
  naturality _ _ θ := funext fun x => Steps.Witness.ext (funext fun i =>
    congrFun ((pair c d i).naturality θ) x)

theorem back (x : ConeData d n) :
    (series c h d).toUnion.app (op ⦋n⦌) ((sectionMap c h d).app (op ⦋n⦌) x) = x := by
  apply T.detection
  intro i
  refine ((series c h d).tail_eq _ i).trans ?_
  exact (congrArg ((T.U d i).δ 0) (right_pair c d i x)).trans (erase _ _)

end GLCFoundations.Stairs
