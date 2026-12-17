import GLCSeqTetra
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Coherent
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly SimplicialCategory CoherentNerve.Corner
open Ordinal (interval adjacent_index)
variable {k : Type u} [Field k] (D : naturals ⟶ ambient k) {a b : ℕ}

/-- Clamp all indices after the first three to 2. -/
def clip {t : SimplexCategoryᵒᵖ} (z : naturals.{u}.obj t) : t.unop ⟶ ⦋2⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨min (z.down.obj i) 2,
    by change min _ 2 < 3; omega⟩,fun _ _ h =>
      min_le_min (leOfHom (z.down.map (homOfLE h))) le_rfl⟩

def firstThree : naturals.{u} _⦋2⦌ :=
  ULift.up (show ComposableArrows ℕ 2 from {
    obj := Fin.val
    map h := homOfLE (leOfHom h)
    map_id _ := Subsingleton.elim _ _
    map_comp _ _ := Subsingleton.elim _ _ })

theorem clip_first : clip firstThree.{u} = 𝟙 _ := by
  ext i : 3
  exact Fin.ext (min_eq_left (Fin.le_last i))

theorem beyond_spine : ¬ ∃ z, inclusion.app _ z = firstThree.{u} := by
  intro e
  have h : 2 ≤ 0+1 := (range_iff _).mp e 2
  omega

def repeatLast {S : SSet.{u}} (x : S _⦋2⦌) : naturals ⟶ S where
  app _ z := S.map (clip z).op x
  naturality r s θ := by
    funext z
    exact FunctorToTypes.map_comp_apply S (clip z).op θ x

theorem first_value {S : SSet.{u}} (x : S _⦋2⦌) :
    (repeatLast x).app _ firstThree = x := by
  change S.map (clip firstThree).op x = _
  rw [clip_first,op_id,FunctorToTypes.map_id_apply]

theorem same_edges {S : SSet.{u}} {x y : S _⦋2⦌}
    (h : ∀ i, S.δ i x = S.δ i y) (e : naturals _⦋1⦌) :
    (repeatLast x).app _ e = (repeatLast y).app _ e := by
  have ns : ¬ Function.Surjective (clip e).toOrderHom := by
    intro hs
    have hc : Fintype.card (Fin 3) ≤ Fintype.card (Fin 2) := Fintype.card_le_of_surjective _ hs
    simp at hc
  obtain ⟨j,hj⟩ := not_forall.mp ns
  obtain ⟨g,hg⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' (clip e) j (fun i hi => hj ⟨i,hi⟩)
  change S.map (clip e).op x = S.map (clip e).op y
  rw [hg,op_comp,FunctorToTypes.map_comp_apply,FunctorToTypes.map_comp_apply]
  exact congrArg (S.map g.op) (h j)

end GLCFoundations.FieldStages.Weights.Telescope.Coherent
