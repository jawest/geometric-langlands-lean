import GLCFilteredCanonical
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J]
variable {X Y A B : Ch k} {D : J ⥤ Ch k} {t : Cocone D}
open Simplicial Opposite SimplicialCategory
open CoherentNerve CoherentNerve.Cocones
variable {n m : ℕ}

open FieldStages.Weights.Telescope.Idem

open Transfer (chain_of_edge namedLeg sides)
abbrev full (D : J ⥤ Ch k) := under (nerveDiagram D)
abbrev apex (z : ConeData (nerveDiagram D) 0) : Ch k := simplicialNerveVertices z.tip

structure Comparison (D : J ⥤ Ch k) where
  source : ConeData (nerveDiagram D) 0
  initial : IsColimitVertex (nerveDiagram D) source
  arrow : (full D) _⦋1⦌
  start : (full D).δ 1 arrow = source
  finish : (full D).δ 0 arrow = canonical D
  map : apex source ⟶ point D
  tip : arrow.tip = edge map

theorem exists_comparison (D : J ⥤ Ch k) : Nonempty (Comparison D) := by
  obtain ⟨z,h⟩ := Assembly.Union.Tower.lifted_colimit
    (K := CategoryTheory.nerve (J)) (nerveDiagram D)
  obtain ⟨a,i,j⟩ := Square.initial_edge h (canonical D)
  obtain ⟨f,t⟩ := chain_of_edge (X := apex z) (Y := point D) a.tip
    ((congrArg ConeData.tip i).trans (simplicialNerveVertices.injective rfl))
    (congrArg ConeData.tip j)
  exact ⟨z,h,a,i,j,f,t⟩

namespace Comparison
variable (c : Comparison D) {S T : J}

theorem factors (S : J) :
    ∃ g : D.obj S ⟶ apex c.source, c.source.cells.app _ (vertex S) = edge g ∧
      Nonempty (Homotopy (g ≫ c.map) (leg D S)) := by
  let v := vertex S
  obtain ⟨g,r⟩ := chain_of_edge (X := D.obj S) (Y := apex c.source)
    (Transfer.leg v c.source)
    ((namedLeg v c.source).src_eq.trans (simplicialNerveVertices.injective rfl))
    ((namedLeg v c.source).tgt_eq.trans (simplicialNerveVertices.injective rfl))
  obtain ⟨a,b,d⟩ := sides v c.start c.finish
  have h := gen_triangle g c.map (leg D S) (c.arrow.cells.app _ v)
    ⟨a.trans r,b.trans c.tip,d.trans (legs D S)⟩
  rw [← gen_comp] at h
  exact ⟨g,r,(mappingGen_eq_iff k _ _).mp h.symm⟩

abbrev legMap (S : J) := (c.factors S).choose

theorem leg_to_map (S : J) (i : ℤ) :
    homologyMap (c.legMap S) i ≫ homologyMap c.map i = homologyMap (leg D S) i := by
  rw [← homologyMap_comp,(c.factors S).choose_spec.2.some.homologyMap_eq]

/-- The compatibility used on cohomology is supplied by the
given cocone's mixed 2-simplex. -/
theorem leg_triangle (e : S ⟶ T) :
    Nonempty (Homotopy (c.legMap S) (D.map e ≫ c.legMap T)) := by
  let u := interval e
  let w := c.source.cells.app (op ⦋1⦌) u
  have t : (ambient k).δ 2 w = edge (D.map e) := by
    change (ambient k).map (SimplexCategory.δ (2 : Fin 3)).op _ = _
    rw [show SimplexCategory.δ (2 : Fin 3) = front 1 0 by ext i : 3; fin_cases i <;> rfl]
    have b : (ambient k).map (front 1 0).op w = (nerveDiagram D).app _ u :=
      congrFun (NatTrans.congr_app c.source.base _) u
    rw [b]
    change strict (ComposableArrows.mk₁ (e) ⋙ D) = _
    apply congrArg (@strict (Ch k) _ _ 1)
    refine ComposableArrows.ext₁ rfl rfl ?_
    rw [eqToHom_refl,eqToHom_refl,id_comp,comp_id]
    rfl
  have r (i : Fin 2) : (ambient k).δ i.castSucc w =
      c.source.cells.app _ ((shape J).δ i u) := by
    change (ambient k).map (SimplexCategory.δ i.castSucc).op _ = _
    rw [show SimplexCategory.δ i.castSucc = both (SimplexCategory.δ i) (𝟙 ⦋0⦌) by
      ext j : 3; fin_cases i <;> fin_cases j <;> rfl]
    exact (congrFun (c.source.cells.naturality (SimplexCategory.δ i).op) u).symm
  have a : (shape J).δ 0 u = vertex T := ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  have b : (shape J).δ 1 u = vertex S := ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  have l := r 0
  have g := r 1
  rw [a,(c.factors T).choose_spec.1] at l
  rw [b,(c.factors S).choose_spec.1] at g
  apply (mappingGen_eq_iff k _ _).mp
  rw [gen_comp]
  exact gen_triangle _ _ _ w ⟨t,l,g⟩

end Comparison

end GLCFoundations.FilteredField
