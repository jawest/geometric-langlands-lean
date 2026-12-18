import GLCWindowGlue
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Windows
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides)
variable {J : Type u} [SmallCategory J] {D : J ⥤ Ch k}

/-- The zero horn compares two legs over the identity of the target.
Its middle face records the prescribed homotopy. -/
theorem cross {K : SSet.{u+1}} {d : K ⟶ ambient k} (a b : ConeData d 1)
    (e : (under d).δ 1 a = (under d).δ 1 b)
    {f g : X ⟶ T} (l : a.tip = edge f) (r : b.tip = edge g) (h : gen f = gen g) :
    ∃ w : ConeData d 1, (under d).δ 1 w = (under d).δ 0 a ∧
      (under d).δ 0 w = (under d).δ 0 b ∧ w.tip = edge (𝟙 T) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  have p : gen g = gen (f ≫ 𝟙 T) := by rw [comp_id,h]
  obtain ⟨u,i,j⟩ := (homotopy_iff_mappingEdge k _ _).mp ((mappingGen_eq_iff k _ _).mp p)
  obtain ⟨v,y,z⟩ := withPath_faces f (𝟙 T) u j g i
  obtain ⟨q,qa,qb,t⟩ := Assembly.Frame.zero_horn (Assembly.target_lifts d) a b e
    (withPath f (𝟙 T) u j) (v.trans l.symm) (z.trans r.symm)
  exact ⟨(under d).δ 0 q,
    (SSet.δ_comp_δ_apply (Fin.zero_le (1 : Fin 2)) q).symm.trans (congrArg ((under d).δ 0) qa),
    (SSet.δ_comp_δ_apply (Fin.zero_le (0 : Fin 2)) q).symm.trans (congrArg ((under d).δ 0) qb),
    (congrArg ((ambient k).δ 0) t).trans y⟩

variable (c : Comparison D)
structure Lift (c : Comparison D) (f : apex c.source ⟶ T) where
  step : ConeData (nerveDiagram D) 1
  start : (full D).δ 1 step = c.source
  over : step.tip = edge f

def lift (f : apex c.source ⟶ T) : Lift c f := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  apply Classical.choice
  obtain ⟨a,h,t⟩ := Assembly.lift_edge (Assembly.target_lifts (nerveDiagram D))
    c.source (edge f) (simplicialNerveVertices.injective rfl)
  exact ⟨⟨a,h,t⟩⟩

namespace Lift
variable {c} {f g : apex c.source ⟶ T} (a : Lift c f) (b : Lift c g)
abbrev result := (full D).δ 0 a.step

theorem reads (j : J) : ∃ u : D.obj j ⟶ T, a.result.cells.app _ (vertex j) = edge u ∧
    gen u = gen (c.legMap j ≫ f) := by
  have ht : a.result.tip = Right.point T :=
    (congrArg ((ambient k).δ 0) a.over).trans (simplicialNerveVertices.injective rfl)
  let v := vertex j
  obtain ⟨u,e⟩ := chain_of_edge (X := D.obj j) (Y := T) (a.result.cells.app _ v)
    ((namedLeg v a.result).src_eq.trans (simplicialNerveVertices.injective rfl))
    ((namedLeg v a.result).tgt_eq.trans ht)
  obtain ⟨l,r,w⟩ := sides v a.start (show (full D).δ 0 a.step = a.result from rfl)
  refine ⟨u,e,?_⟩
  rw [gen_comp]
  exact gen_triangle _ _ _ (a.step.cells.app _ v)
    ⟨l.trans (c.factors j).choose_spec.1,r.trans a.over,w.trans e⟩

theorem compare {W : (shape J).Subcomplex} (p : EndCap W.ι)
    (h : ∀ j, gen (c.legMap j ≫ f) = gen (c.legMap j ≫ g)) :
    ∃ w : ConeData (W.ι ≫ nerveDiagram D) 1,
      (under _).δ 1 w = (restrict W.ι rfl).app _ a.result ∧
      (under _).δ 0 w = (restrict W.ι rfl).app _ b.result ∧ w.tip = edge (𝟙 T) := by
  let j := p.top.down.obj 0
  have e : p.top = vertex j := ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  obtain ⟨u,l,hu⟩ := a.reads j
  obtain ⟨v,r,hv⟩ := b.reads j
  erw [← p.reach_end a.result,← p.reach_end b.result]
  apply cross _ _ ((p.reach_start a.result).trans (p.reach_start b.result).symm)
    _ _ (hu.trans ((h j).trans hv.symm))
  · exact (congrArg (a.result.cells.app _) e).trans l
  exact (congrArg (b.result.cells.app _) e).trans r

end Lift

end GLCFoundations.FilteredField.Windows
