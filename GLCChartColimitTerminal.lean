import GLCChartColimitCollapse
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

open FieldStages.Weights.Telescope.Idem.Transfer (single pair)

/-- A cone in the indexing shape with identity at the top and
strictly repeated final vertex. -/
structure Normal (c : EndCap (𝟙 K)) : Prop where
  unit : c.add c.top = K.σ 0 c.top
  twice : ∀ {n} (a : K _⦋n⦌), c.add (c.add a) = K.map (fold n).op (c.add a)

variable {c : EndCap (𝟙 K)} (h : Normal c)
include h

theorem base_flat (d : K ⟶ S) :
    c.reach (c.baseCone d) = (under d).σ 0 (c.baseCone d) := by
  apply ConeData.ext
  · change S.map (single 0).op (d.app _ (c.add c.top)) = S.σ 0 (d.app _ c.top)
    rw [show single 0 = 𝟙 ⦋1⦌ from by ext i : 3;fin_cases i <;> rfl,
      op_id,FunctorToTypes.map_id_apply,h.unit]
    exact congrFun (d.naturality _) c.top
  apply NatTrans.ext
  funext t a
  let n := t.unop.len
  change S.map (pair n).op (S.map (single (n+1)).op (d.app _ (c.add (c.add (n:=n) a)))) =
    S.map (both (𝟙 ⦋n⦌) (SimplexCategory.σ (0 : Fin 1))).op
      (S.map (single n).op (d.app _ (c.add (n:=n) a)))
  rw [h.twice,FunctorToTypes.naturality,← FunctorToTypes.map_comp_apply,
    ← FunctorToTypes.map_comp_apply,← FunctorToTypes.map_comp_apply,← op_comp,← op_comp,
    ← op_comp,assoc,fold_pair]

variable [SSet.Quasicategory S]

theorem terminal_colimit (d : K ⟶ S) : IsColimitVertex d (c.baseCone d) := by
  refine Fixed.initial c _ ((under d).σ 0 ((under d).σ 0 (c.baseCone d))) ?_
    (Fixed.flat _ _ 1)
  exact (Fixed.flat _ _ 0).trans (base_flat h d).symm

theorem terminal_test {d : K ⟶ S} (z : ConeData d 0) :
    IsColimitVertex d z ↔ Witness S (z.cells.app _ c.top) := by
  have l : RightInitial (X:=under d) ((under d).δ 1 (c.reach z)) := by
    erw [c.reach_start z]
    exact terminal_colimit h d
  have r := test_edge _ (target_lifts d) (c.reach z) l
  erw [c.reach_end z] at r
  exact r

end GLCFoundations.ChartColimit
