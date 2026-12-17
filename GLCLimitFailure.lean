import GLCLimitLines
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
variable {A B U V W : Ch k} (n : ℕ)
namespace Example
open HomologicalComplex PerfectNerve

theorem nonzero (i : ℕ) : witness i ≠ 0 := by
  intro h
  exact outside i 0 ((map_zero _).trans h.symm)

/-- The identity of the telescope does not factor even up to chain homotopy. -/
theorem no_retract (i : ℕ) (z : (HomotopyCategory.quotient _ _).obj T ⟶
    (HomotopyCategory.quotient _ _).obj (tower i)) :
    z ≫ (HomotopyCategory.quotient _ _).map (legMap addLine i) ≠ 𝟙 _ := by
  intro e
  let v := encode 1 source T (witness i)
  let w := (encode 1 source (tower i)).symm (v ≫ z)
  apply outside i w
  apply (encode 1 source T).injective
  rw [encode_push,show encode 1 source (tower i) w = v ≫ z from
    (encode 1 source (tower i)).apply_symm_apply _,assoc,e,comp_id]

theorem infinite : ¬ Good T := by
  intro a
  obtain ⟨i,z,h⟩ := factors addLine (support (ULift.{0} ℕ) a)
    (𝟙 ((HomotopyCategory.quotient _ _).obj T))
  exact no_retract i z h

theorem no_homotopy (i : ℕ) (g : T ⟶ tower i) :
    ¬ Nonempty (Homotopy (g ≫ legMap addLine i) (𝟙 T)) := by
  rintro ⟨h⟩
  have e := HomotopyCategory.eq_of_homotopy _ _ h
  rw [Functor.map_comp,CategoryTheory.Functor.map_id] at e
  exact no_retract i _ e

theorem missed_id (i : ℕ) (x : mappingHomology ℚ 0 T (tower i)) :
    (push 0 T (legMap addLine i)).hom x ≠ normalizedId ℚ T := by
  intro e
  apply no_retract i (normalizedHomotopyEquiv ℚ T (tower i) x)
  have h := normalizedHomotopyEquiv_naturality ℚ (𝟙 T) (legMap addLine i) x
  rw [CategoryTheory.Functor.map_id,id_comp] at h
  exact h.symm.trans ((congrArg (normalizedHomotopyEquiv ℚ T T) e).trans
    (normalizedHomotopyEquiv_id ℚ T))

theorem fails_colimit : ¬ Nonempty (IsColimit (Compact.cone addLine 0 T)) := by
  rintro ⟨t⟩
  obtain ⟨i,x,e⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget (Mod ℚ)) t) (normalizedId ℚ T)
  exact missed_id i x e

end Example

end GLCFoundations.FieldStages.Weights.Telescope.Compact
