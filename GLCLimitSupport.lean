import GLCLimitPartial
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Compact
open scoped Classical
open CochainComplex CoherentNerve
variable {k : Type u} [Field k] {F : ℕ → Ch k} (f : ∀ j, F j ⟶ F (j+1))
local notation "K" => HomotopyCategory (Mod k) (ComplexShape.up ℤ)
local notation "Q" => HomotopyCategory.quotient (Mod k) (ComplexShape.up ℤ)
variable {X : HomotopyCategory (Mod k) (ComplexShape.up ℤ)}

/-- Compactness is unchanged by shifting the source. -/
theorem shifted_support (a : CoproductFiniteSupport (ULift.{u} ℕ) X) (r : ℤ) :
    CoproductFiniteSupport (ULift.{u} ℕ) (X⟦r⟧) := by
  let e := shiftEquiv' K r (-r) (add_neg_cancel r)
  let b := e.toAdjunction
  letI : e.inverse.Additive := inferInstanceAs (CategoryTheory.shiftFunctor K (-r)).Additive
  intro B t ht x
  obtain ⟨s,g,h⟩ := a (FieldStages.image e.inverse t) (imageColimit e.inverse ht)
    (b.homEquiv X _ x)
  refine ⟨s,fun j => (b.homEquiv X _).symm (g j),?_⟩
  apply (b.homEquiv X _).injective
  rw [h,Adjunction.homEquiv_unit,Functor.map_sum,Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Adjunction.homEquiv_unit,b.homEquiv_naturality_right,Equiv.apply_symm_apply]
  rfl

variable (G : Ch k ⥤ HomotopyCategory (Mod k) (ComplexShape.up ℤ)) [PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) G]
variable (a : CoproductFiniteSupport (ULift.{u} ℕ) X)
include a

theorem finite (x : X ⟶ G.obj (sum F)) :
    ∃ (s : Finset (ULift.{u} ℕ)) (g : ∀ j, X ⟶ G.obj (family F j)),
      x = ∑ j ∈ s, g j ≫ G.map (inc F j.down) :=
  a (FieldStages.image G _) (imageColimit G (coproductIsCoproduct (family F))) x

/-- Injectivity of the difference on maps from a compact source,
also after any coproduct-preserving functor. -/
theorem inject (x : X ⟶ G.obj (sum F)) (e : x ≫ G.map (diff f) = 0) : x = 0 := by
  obtain ⟨s,g,h⟩ := finite G a x
  let N := s.sup ULift.down
  have r : x ≫ G.map (diff f) ≫ G.map (partialInverse f N) = x := by
    rw [h,Preadditive.sum_comp]
    apply Finset.sum_congr rfl
    intro j hj
    rw [assoc,← G.map_comp,← G.map_comp,partial_recovers _ (Finset.le_sup hj)]
  rw [← assoc,e,zero_comp] at r
  exact r.symm

variable [G.Additive]
theorem kill_fold (x : X ⟶ G.obj (sum F)) :
    ∃ b : ℕ, ∀ N > b, x ≫ G.map (diff f) ≫ G.map (foldTo f N) = 0 := by
  obtain ⟨s,g,h⟩ := finite G a x
  refine ⟨s.sup ULift.down,fun N hN => ?_⟩
  rw [h,Preadditive.sum_comp]
  apply Finset.sum_eq_zero
  intro j hj
  rw [assoc,← G.map_comp,← G.map_comp,fold_diff _ (lt_of_le_of_lt (Finset.le_sup hj) hN),
    G.map_zero,comp_zero]

end GLCFoundations.FieldStages.Weights.Telescope.Compact
