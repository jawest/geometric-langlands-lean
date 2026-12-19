import GLCStairsBridge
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

open FieldStages.Weights.Telescope.Idem.Transfer (single)
open ChartColimit (Normal)

variable {T : Tower K} (c : ∀ i, EndCap (𝟙 (T.dom i : SSet)))
    (h : ∀ i, Normal (c i)) (d : K ⟶ S)

def key (i : ℕ) : K _⦋1⦌ :=
  (T.dom (i+1)).ι.app _ ((c (i+1)).add ((T.inc i).app _ (c i).top))

variable [SSet.Quasicategory S]

theorem read_edge (i : ℕ) :
    (series c h d).edgeAt i = d.app _ (key c i) := by
  change S.map (single 0).op (d.app _ (key c i)) = _
  rw [show single 0 = 𝟙 ⦋1⦌ from by ext j : 3;fin_cases j <;> rfl,
    op_id,FunctorToTypes.map_id_apply]

theorem read_pair (i : ℕ) (x : ConeData d n) :
    Steps.projected ((sectionMap c h d).app (op ⦋n⦌) x) i = x.cells.app _ (key c i) := by
  change S.map (SpaceBridge.reassoc 0 n).op (x.cells.app _ (key c i)) = _
  rw [show SpaceBridge.reassoc 0 n = 𝟙 (block 1 n) from by ext j : 3;rfl,
    op_id,FunctorToTypes.map_id_apply]
  rfl

variable (a : naturals ⟶ K) (e : ∀ i, a.app _ (inclusion.app _ (generator i)) = key c i)
include e

theorem spine_eq : inclusion ≫ (a ≫ d) = (series c h d).seq := by
  apply spine_ext
  intro i
  rw [Steps.seq,assemble_gen,read_edge]
  exact congrArg (d.app _) (e i)

/-- Equality of the two paths into the full spine cocone object, also
on higher target parameters. -/
theorem on_parameters (x : ConeData d n) :
    (series c h d).toSpine.app (op ⦋n⦌) ((sectionMap c h d).app (op ⦋n⦌) x) =
    (Cocones.restrict inclusion (spine_eq c h d a e)).app _
      ((Cocones.restrict a rfl).app _ x) := by
  apply Steps.detect
  intro i
  refine (Steps.raw_assemble _ _).trans ((read_pair c h d i x).trans ?_)
  exact congrArg (x.cells.app _) (e i).symm

include h in
theorem criterion (x : ConeData d 0) :
    IsColimitVertex d x ↔ IsColimitVertex (a ≫ d) ((Cocones.restrict a rfl).app _ x) := by
  have q := (series c h d).initial_iff_spine ((sectionMap c h d).app (op ⦋0⦌) x)
  rw [back,on_parameters c h d a e] at q
  exact q.symm.trans (FieldStages.Weights.Telescope.Ordinal.initial_iff (spine_eq c h d a e) _).symm

end GLCFoundations.Stairs
