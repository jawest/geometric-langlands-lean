import GLCWideCriterion
import GLCCappedTest
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Wide
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides)
open Windows (Bounds part increasing flat)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J] {X Y A B T : Ch k}
  {i j l : J} {K : SSet.{u+1}} {g : shape J ⟶ ambient k}

namespace Rational
open FieldStages.Weights.Telescope.Idem.Rational (cube)
open FieldStages.Weights.Telescope.Compact (push push_comp push_id push_zero)
open SpaceBridge.Example (loop source good survives)
open SpaceBridge (Based)
open Moore
open FieldStages.Weights
open scoped ZeroObject

abbrev Index := Finset (Set ℕ)
abbrev family : Set ℕ → Ch ℚ := fun _ => cube
abbrev total := ∐ family
abbrev x := FiniteSupport.cone family
abbrev putAt (j : Set ℕ) : cube ⟶ total := Sigma.ι family j
def project (j : Set ℕ) : total ⟶ cube :=
  Sigma.desc (f := family) fun i => if i = j then 𝟙 _ else 0

theorem leg_read (s : Index) : Wide.inc x s = FiniteSupport.inc family s :=
  edge_injective ((leg_exists x (vertex s)).choose_spec.symm.trans (FiniteSupport.leg_edge family s))

theorem project_leg (j : Set ℕ) (s : Index) (h : j ∉ s) :
    Wide.inc x s ≫ project j = 0 := by
  rw [leg_read]
  apply Sigma.hom_ext
  intro i
  change FieldStages.leg family s i ≫ _ = _
  have a : FieldStages.leg family s i ≫ FiniteSupport.inc family s = putAt i.val :=
    FieldStages.include_leg (FiniteSupport.sumFan family) s i
  have e : i.val ≠ j := fun r => h (r ▸ i.property)
  rw [← assoc,a,putAt,project,Sigma.ι_desc,if_neg e,comp_zero]

theorem nz : loop ≠ 0 := by
  intro q
  exact survives (by rw [q,map_zero])

/-- The class is supported at a stage by the theorem, yet every proposed
countable collection of stages misses a class even up to based homotopy. -/
theorem omitted (c : ℕ → Index) :
    (¬ ∀ a : Index, ∃ n, a ≤ c n) ∧
    ∃ v : loops source total,
      (∃ s, ∃ y : loops source (stage (FiniteSupport.strictDiagram family) s),
        Based (send source (Wide.inc x s) y) v) ∧
      ∀ n, ¬ ∃ y : loops source (stage (FiniteSupport.strictDiagram family) (c n)),
        Based (send source (Wide.inc x (c n)) y) v := by
  obtain ⟨j,h⟩ := FiniteSupport.diagonal c
  obtain ⟨u,e⟩ := edgeClass_surjective ((maps source).obj cube) loop
  let v := send source (putAt j) u
  letI := FieldStages.filtered (Set ℕ)
  refine ⟨FiniteSupport.no_countable_cofinal c,v,lift_loop (Direct.colimit family) good v,?_⟩
  rintro n ⟨y,q⟩
  have a := square.mp q
  unfold v at a
  erw [action,action (putAt j) u] at a
  have b := congrArg (fun p => (push 1 source (project j)).hom p) a
  change (push 1 source (Wide.inc x (c n)) ≫ push 1 source (project j)).hom (edgeClass _ y) =
    (push 1 source (putAt j) ≫ push 1 source (project j)).hom (edgeClass _ u) at b
  have one : putAt j ≫ project j = 𝟙 cube :=
    (Sigma.ι_desc (f := family) (fun i => if i = j then 𝟙 cube else 0) j).trans (if_pos rfl)
  rw [push_comp,push_comp,one,push_id,project_leg _ _ (h n),push_zero] at b
  exact nz (e.symm.trans b.symm)

abbrev Big := Index × (ℕ × ℕ)
abbrev forgetLabel := SSet.uliftFunctor.{1}.map
  (nerveMap (CategoryTheory.Prod.snd Index (ℕ × ℕ)))
abbrev insertLabel := SSet.uliftFunctor.{1}.map
  (nerveMap (CategoryTheory.Prod.sectR (∅ : Index) (ℕ × ℕ)))
abbrev coherent := forgetLabel ≫ Capped.Grid.diagram
abbrev mapped := coherent ≫ Spaces.toSpaces FiberCone.Cospan.line
abbrev flag (i j : Fin 2) := insertLabel.app _ (Capped.Grid.flag i j)

/-- On a filtered shape with no countable cofinal sequence, keep both
signed tracks on triangles with the very same boundary. -/
theorem tracks (c : ℕ → Big) :
    (¬ ∀ a : Big, ∃ n, a ≤ c n) ∧
    (∀ i, Spaces.nerve.δ i (mapped.app _ (flag 1 0)) =
      Spaces.nerve.δ i (mapped.app _ (flag 0 1))) ∧
    mapped.app _ (flag 1 0) ≠ mapped.app _ (flag 0 1) ∧
    ∃ w : ConeData coherent 0, IsColimitVertex coherent w ∧
      ∀ n, Nonempty (IsColimit (Wide.cone w n FiberCone.Cospan.line)) := by
  have no : ¬ ∀ a : Big, ∃ n, a ≤ c n := by
    intro h
    apply FiniteSupport.no_countable_cofinal (fun n => (c n).1)
    intro s
    obtain ⟨n,r⟩ := h (s,0,0)
    exact ⟨n,r.1⟩
  obtain ⟨w,h⟩ := Assembly.Union.Tower.lifted_colimit (K := nerve Big) coherent
  letI := FieldStages.filtered (Set ℕ)
  exact ⟨no,Capped.Grid.regression.1,Capped.Grid.changed,w,h,fun n =>
    ⟨mapping_colimit h n (Telescope.Compact.Example.line_good 0)⟩⟩

end Rational

end GLCFoundations.FilteredField.Wide
