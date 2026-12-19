import GLCCappedFiltered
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

abbrev objAt (d : K ⟶ ambient k) (v : K _⦋0⦌) := simplicialNerveVertices (d.app _ v)
abbrev stage (g : shape J ⟶ ambient k) (j : J) := objAt g (vertex j)
abbrev tip {d : K ⟶ ambient k} (x : ConeData d 0) := simplicialNerveVertices x.tip

theorem arrow_exists (g : shape J ⟶ ambient k) (f : i ⟶ j) :
    ∃ u : stage g i ⟶ stage g j, g.app _ (interval f) = edge u := by
  have h (a : Fin 2) := (congrFun (g.naturality (SimplexCategory.δ a).op) (interval f)).symm
  have a : (shape J).δ 0 (interval f) = vertex j := ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  have b : (shape J).δ 1 (interval f) = vertex i := ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  exact chain_of_edge _ ((h 1).trans ((congrArg (g.app _) b).trans (simplicialNerveVertices.injective rfl)))
    ((h 0).trans ((congrArg (g.app _) a).trans (simplicialNerveVertices.injective rfl)))

abbrev along (g : shape J ⟶ ambient k) (f : i ⟶ j) := (arrow_exists g f).choose

theorem leg_exists {d : K ⟶ ambient k} (x : ConeData d 0) (v : K _⦋0⦌) :
    ∃ u : objAt d v ⟶ tip x, x.cells.app _ v = edge u :=
  chain_of_edge _ ((namedLeg v x).src_eq.trans (simplicialNerveVertices.injective rfl))
    ((namedLeg v x).tgt_eq.trans (simplicialNerveVertices.injective rfl))

abbrev inc (x : ConeData g 0) (j : J) := (leg_exists x (vertex j)).choose

theorem unit (g : shape J ⟶ ambient k) (i : J) : along g (𝟙 i) = 𝟙 _ := by
  apply edge_injective
  rw [← (arrow_exists g (𝟙 i)).choose_spec, ConeRotation.identity_edge]
  have e : interval (𝟙 i) = (shape J).σ 0 (vertex i) := by
    exact ULift.ext _ _ (nerve.σ₀_mk₀_eq i).symm
  rw [e]
  refine (congrFun (g.naturality (SimplexCategory.σ (0 : Fin 1)).op) (vertex i)).trans ?_
  exact congrArg ((ambient k).σ 0) (simplicialNerveVertices.injective rfl)

theorem pair (g : shape J ⟶ ambient k) (f : i ⟶ j) (p : j ⟶ l) :
    Nonempty (Homotopy (along g (f ≫ p)) (along g f ≫ along g p)) := by
  let z : (shape J) _⦋2⦌ := ULift.up (ComposableArrows.mk₂ f p)
  have r (a : Fin 3) : (ambient k).δ a (g.app _ z) =
      g.app _ (ULift.up ((nerve J).δ a (ComposableArrows.mk₂ f p))) :=
    (congrFun (g.naturality (SimplexCategory.δ a).op) z).symm
  apply (mappingGen_eq_iff k _ _).mp
  rw [gen_comp]
  refine gen_triangle _ _ _ (g.app _ z) ⟨(r 2).trans ?_,(r 0).trans ?_,(r 1).trans ?_⟩
  · rw [nerve.δ₂_mk₂_eq]; exact (arrow_exists g f).choose_spec
  · rw [nerve.δ₀_mk₂_eq]; exact (arrow_exists g p).choose_spec
  rw [nerve.δ₁_mk₂_eq]
  exact (arrow_exists g (f ≫ p)).choose_spec

theorem relation (x : ConeData g 0) (f : i ⟶ j) :
    Nonempty (Homotopy (inc x i) (along g f ≫ inc x j)) := by
  let u := interval f
  let w := x.cells.app (op ⦋1⦌) u
  have t : (ambient k).δ 2 w = edge (along g f) := by
    change (ambient k).map (SimplexCategory.δ (2 : Fin 3)).op _ = _
    rw [show SimplexCategory.δ (2 : Fin 3) = front 1 0 by ext a : 3; fin_cases a <;> rfl]
    exact (congrFun (NatTrans.congr_app x.base _) u).trans (arrow_exists g f).choose_spec
  have r (a : Fin 2) : (ambient k).δ a.castSucc w = x.cells.app _ ((shape J).δ a u) := by
    change (ambient k).map (SimplexCategory.δ a.castSucc).op _ = _
    rw [show SimplexCategory.δ a.castSucc = both (SimplexCategory.δ a) (𝟙 ⦋0⦌) by
      ext b : 3; fin_cases a <;> fin_cases b <;> rfl]
    exact (congrFun (x.cells.naturality (SimplexCategory.δ a).op) u).symm
  have a : (shape J).δ 0 u = vertex j := ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  have b : (shape J).δ 1 u = vertex i := ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  apply (mappingGen_eq_iff k _ _).mp
  rw [gen_comp]
  exact gen_triangle _ _ _ w ⟨t,
    (r 0).trans ((congrArg (x.cells.app _) a).trans (leg_exists x _).choose_spec),
    (r 1).trans ((congrArg (x.cells.app _) b).trans (leg_exists x _).choose_spec)⟩

end GLCFoundations.FilteredField.Wide
