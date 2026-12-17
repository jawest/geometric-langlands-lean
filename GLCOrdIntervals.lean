import GLCOrdTransfer

/-! The full cocone prescribes a triangle for every comparable
pair, with the composite chain map as front edge. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Ordinal
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly Cocones.Lifting
open SimplicialModule.Boundary
variable {n m l : ℕ} {s t : SimplexCategoryᵒᵖ} {S K E : SSet.{u}}
variable {d : K ⟶ S} {i : Fin (n+3)}
open SimplicialCategory CoherentNerve.Corner
variable {k : Type u} [Field k] {F : ℕ → Ch k} (f : ∀ j, F j ⟶ F (j+1))
variable {a b : ℕ}

def interval (h : a ≤ b) : naturals.{u} _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ (homOfLE h))

theorem adjacent_index (j : ℕ) :
    interval.{u} (Nat.le_add_right j 1) = inclusion.app _ (generator j) := by
  apply ULift.ext
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact Subsingleton.elim _ _

abbrev chain (h : a ≤ b) : F a ⟶ F b := (Functor.ofSequence f).map (homOfLE h)
abbrev triangle (h : a ≤ b) : (ambient k) _⦋2⦌ :=
  (chosen f).cells.app _ (interval h)

theorem on_adjacent (j : ℕ) : triangle f (Nat.le_add_right j 1) = triangleAt f j := by
  rw [triangle,adjacent_index]
  exact same_triangle f j

theorem front_edge (h : a ≤ b) :
    (ambient k).δ 2 (triangle f h) = edge (chain f h) := by
  change (ambient k).map (SimplexCategory.δ (2 : Fin 3)).op _ = _
  rw [← Span.base_zero]
  refine (congrFun (NatTrans.congr_app (chosen f).base _) (interval h)).trans ?_
  apply congrArg (@strict _ _ _ 1)
  refine ComposableArrows.ext₁ rfl rfl ?_
  rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  rfl

theorem left_vertex (h : a ≤ b) :
    naturals.{u}.δ 1 (interval h) = naturals.δ 1 (interval (Nat.le_add_right a 1)) :=
  ULift.ext _ _ (ComposableArrows.ext₀ rfl)

theorem right_vertex (h : a ≤ b) :
    naturals.{u}.δ 0 (interval h) = naturals.δ 1 (interval (Nat.le_add_right b 1)) :=
  ULift.ext _ _ (ComposableArrows.ext₀ rfl)

theorem left_leg (h : a ≤ b) :
    (ambient k).δ 1 (triangle f h) = edge (legMap f a) := by
  have e := congrArg ((chosen f).cells.app (op ⦋0⦌)) (left_vertex h)
  change (chosen f).cells.app _ (naturals.map (SimplexCategory.δ (1 : Fin 2)).op _) =
    (chosen f).cells.app _ (naturals.map (SimplexCategory.δ (1 : Fin 2)).op _) at e
  rw [FunctorToTypes.naturality,FunctorToTypes.naturality] at e
  change (ambient k).map (both (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)).op (triangle f h) =
    (ambient k).map (both (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)).op
      (triangle f (Nat.le_add_right a 1)) at e
  rw [both_right,Span.seam_zero,on_adjacent] at e
  exact e.trans (Telescope.triangle_faces f a).2.2

theorem right_leg (h : a ≤ b) :
    (ambient k).δ 0 (triangle f h) = edge (legMap f b) := by
  have e := congrArg ((chosen f).cells.app (op ⦋0⦌)) (right_vertex h)
  change (chosen f).cells.app _ (naturals.map (SimplexCategory.δ (0 : Fin 2)).op _) =
    (chosen f).cells.app _ (naturals.map (SimplexCategory.δ (1 : Fin 2)).op _) at e
  rw [FunctorToTypes.naturality,FunctorToTypes.naturality] at e
  exact ((boundary (triangle f h) (triangle f (Nat.le_add_right b 1))).mp e).trans
    (by rw [Span.seam_zero]; exact left_leg f _)

end GLCFoundations.FieldStages.Weights.Telescope.Ordinal
