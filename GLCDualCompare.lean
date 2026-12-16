import GLCDualSpace

/-! # Reversal identifies all cones with cocones on the reversed diagram -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cones
open Right (arr)
open Span (reverse turn turn_comp turn_turn turn_id)
open Span.Under (RightInitial)
open Reflection (reverse_face reverse_quasi unreverse)
variable {m n p q : ℕ} {X Y K L S : SSet.{u}}
open Cocones (block front back both val blocks)

variable {d : K ⟶ S}

theorem turn_front (p n : ℕ) :
    turn (front p n) ≫ exchange p n = back n p := by
  rw [← turn_exchange p n,← turn_comp,front_exchange,turn_turn]

theorem turn_back (p n : ℕ) :
    turn (back p n) ≫ exchange p n = front n p := by
  rw [← turn_exchange p n,← turn_comp,back_exchange,turn_turn]

theorem turn_both (a : ⦋p⦌ ⟶ ⦋q⦌) (b : ⦋m⦌ ⟶ ⦋n⦌) :
    turn (both a b) ≫ exchange q n = exchange p m ≫ both (turn b) (turn a) := by
  rw [← turn_exchange q n,← turn_comp,both_exchange,turn_comp,turn_exchange,turn_turn]

def toCocone (z : Data d n) : Cocones.ConeData (revMap d) n where
  tip := z.tip
  cells := {
    app := fun t x => S.map (exchange t.unop.len n).op (z.cells _ x)
    naturality := by
      intro t s θ
      funext x
      change S.map (exchange s.unop.len n).op (z.cells _ (K.map (turn (arr θ.unop)).op x)) =
        S.map (turn (both (arr θ.unop) (𝟙 ⦋n⦌))).op
          (S.map (exchange t.unop.len n).op (z.cells _ x))
      rw [z.natural,← FunctorToTypes.map_comp_apply,← FunctorToTypes.map_comp_apply,
        ← op_comp,← op_comp,turn_both,turn_id] }
  base := by
    apply NatTrans.ext; funext t x
    change S.map (turn (front t.unop.len n)).op (S.map (exchange t.unop.len n).op (z.cells _ x)) = _
    rw [← FunctorToTypes.map_comp_apply,← op_comp,turn_front,z.diagram]; rfl
  tail := by
    apply NatTrans.ext; funext t x
    change S.map (turn (back t.unop.len n)).op (S.map (exchange t.unop.len n).op (z.cells _ x)) = _
    rw [← FunctorToTypes.map_comp_apply,← op_comp,turn_back,z.source]; rfl

def fromCocone (z : Cocones.ConeData (revMap d) n) : Data d n where
  tip := z.tip
  cells p x := S.map (exchange n p).op (z.cells.app (op ⦋p⦌) x)
  natural {p q} a x := by
    have h := congrFun (z.cells.naturality (turn a).op) x
    change z.cells.app _ (K.map (turn (turn a)).op x) =
      S.map (turn (both (turn a) (𝟙 ⦋n⦌))).op (z.cells.app _ x) at h
    rw [turn_turn] at h
    rw [h,← FunctorToTypes.map_comp_apply,← FunctorToTypes.map_comp_apply,
      ← op_comp,← op_comp,both_exchange,turn_id]; rfl
  source p x := by
    rw [← FunctorToTypes.map_comp_apply,← op_comp,front_exchange]
    exact congrFun (NatTrans.congr_app z.tail (op ⦋p⦌)) x
  diagram p x := by
    rw [← FunctorToTypes.map_comp_apply,← op_comp,back_exchange]
    exact congrFun (NatTrans.congr_app z.base (op ⦋p⦌)) x

theorem restore (z : Data d n) : fromCocone (toCocone z) = z := by
  apply Data.ext
  · rfl
  funext p x
  change S.map (exchange n p).op (S.map (exchange p n).op _) = _
  rw [← FunctorToTypes.map_comp_apply,← op_comp,exchange_inv,op_id,FunctorToTypes.map_id_apply]; rfl

theorem restore_rev (z : Cocones.ConeData (revMap d) n) : toCocone (fromCocone z) = z := by
  apply Cocones.ConeData.ext
  · rfl
  apply NatTrans.ext; funext t x
  change S.map (exchange t.unop.len n).op (S.map (exchange n t.unop.len).op _) = _
  rw [← FunctorToTypes.map_comp_apply,← op_comp,exchange_inv,op_id,FunctorToTypes.map_id_apply]; rfl

theorem compare_pull (a : ⦋m⦌ ⟶ ⦋n⦌) (z : Data d n) :
    toCocone (z.pull (turn a)) = (toCocone z).pull a := by
  apply Cocones.ConeData.ext
  · rfl
  apply NatTrans.ext; funext t x
  change S.map (exchange t.unop.len m).op (S.map (both (turn a) (𝟙 _)).op _) =
    S.map (turn (both (𝟙 ⦋t.unop.len⦌) a)).op (S.map (exchange t.unop.len n).op _)
  rw [← FunctorToTypes.map_comp_apply,← FunctorToTypes.map_comp_apply,
    ← op_comp,← op_comp,turn_both,turn_id]

def comparison (d : K ⟶ S) : reverse (over d) ≅ Cocones.under (revMap d) where
  hom := {
    app := fun _ => toCocone
    naturality := fun _ _ θ => funext (compare_pull (arr θ.unop)) }
  inv := {
    app := fun _ => fromCocone
    naturality := by
      intro t s θ
      funext z
      change fromCocone (Cocones.ConeData.pull (arr θ.unop) z) =
        Data.pull (turn (arr θ.unop)) (fromCocone z)
      have h := congrArg fromCocone (compare_pull (arr θ.unop) (fromCocone z))
      rw [restore,restore_rev] at h
      exact h.symm }
  hom_inv_id := by apply NatTrans.ext; funext t z; exact restore z
  inv_hom_id := by apply NatTrans.ext; funext t z; exact restore_rev z

end GLCFoundations.CoherentNerve.Cones
