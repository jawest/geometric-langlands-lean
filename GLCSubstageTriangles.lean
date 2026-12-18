import GLCSubstageBridge
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex
open scoped Classical
open FieldStages.Weights (Ch)
variable {k : Type u} [Field k] {X Y A : Ch k}
open scoped FieldStages.Weights
open FieldStages.Weights (ambient)
open CoherentNerve CoherentNerve.Cocones
open Simplicial Opposite SimplicialCategory
open Poset (shape vertex)

namespace Comparison
variable (c : Comparison X) {S T : Stage X}

abbrev legMap (S : Stage X) := (c.factors S).choose

theorem leg_to_map (S : Stage X) (i : ℤ) :
    homologyMap (c.legMap S) i ≫ homologyMap c.map i = homologyMap (inc S) i := by
  rw [← homologyMap_comp,(c.factors S).choose_spec.2.some.homologyMap_eq]

/-- The compatibility used on cohomology is supplied by the
given cocone's mixed 2-simplex. -/
theorem leg_triangle (e : S ≤ T) :
    Nonempty (Homotopy (c.legMap S) (incl e ≫ c.legMap T)) := by
  let u := Poset.interval e
  let w := c.source.cells.app (op ⦋1⦌) u
  have t : (ambient k).δ 2 w = edge (incl e) := by
    change (ambient k).map (SimplexCategory.δ (2 : Fin 3)).op _ = _
    rw [show SimplexCategory.δ (2 : Fin 3) = front 1 0 by ext i : 3; fin_cases i <;> rfl]
    have b : (ambient k).map (front 1 0).op w = (nerveDiagram X).app _ u :=
      congrFun (NatTrans.congr_app c.source.base _) u
    rw [b]
    change strict (ComposableArrows.mk₁ (homOfLE e) ⋙ diagram X) = _
    apply congrArg (@strict (Ch k) _ _ 1)
    refine ComposableArrows.ext₁ rfl rfl ?_
    rw [eqToHom_refl,eqToHom_refl,id_comp,comp_id]
    rfl
  have r (i : Fin 2) : (ambient k).δ i.castSucc w =
      c.source.cells.app _ ((shape (Stage X)).δ i u) := by
    change (ambient k).map (SimplexCategory.δ i.castSucc).op _ = _
    rw [show SimplexCategory.δ i.castSucc = both (SimplexCategory.δ i) (𝟙 ⦋0⦌) by
      ext j : 3; fin_cases i <;> fin_cases j <;> rfl]
    exact (congrFun (c.source.cells.naturality (SimplexCategory.δ i).op) u).symm
  have a : (shape (Stage X)).δ 0 u = vertex T := ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  have b : (shape (Stage X)).δ 1 u = vertex S := ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  have l := r 0
  have g := r 1
  rw [a,(c.factors T).choose_spec.1] at l
  rw [b,(c.factors S).choose_spec.1] at g
  apply (mappingGen_eq_iff k _ _).mp
  rw [gen_comp]
  exact gen_triangle _ _ _ w ⟨t,l,g⟩
end Comparison

end GLCFoundations.FiniteSubcomplex
