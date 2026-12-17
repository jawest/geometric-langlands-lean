import GLCStraightCoherent
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Straight
open CoherentNerve.Span (clock)
open EndpointPath (I run transpose run_pre run_transpose run_eval run_injective)
open PathExtension (endpoint)
open scoped Classical SSet.modelCategoryQuillen
variable {X Y P Q : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}
variable {Z : ℕ → SSet.{u}} {r : ∀ i, Z (i+1) ⟶ Z i}
variable {D E : ℕ ⥤ SSet.{u}} {c : Cocone D}
variable {q : Cocone E}

open FieldStages.Weights FieldStages.Weights.Telescope SimplicialModule
open FieldStages.Weights.Telescope.Compact
variable {k : Type u} [Field k] {F : ℕ → Ch k} (f : ∀ i, F i ⟶ F (i+1))
  (A : Ch k)

open SignedSpan.Rational (line)
namespace Example
variable (i : ℕ)

/-- First evaluate the family at the identity of the target, then
evaluate the resulting adjacent homotopy at the identity of the source. -/
def observed : (sHom line (telescope Test.maps)) _⦋1⦌ :=
  (sample (signed Test.maps line) i).app (op ⦋1⦌)
    ((eId SSet line).app (op ⦋1⦌) PUnit.unit,ULift.up (𝟙 ⦋1⦌))

theorem reads : observed i = actualTrack Test.maps i := by
  rw [observed,sample_eq,signed_at]
  let x := actualTrack Test.maps i
  let y := (eId SSet line).app (op ⦋1⦌) PUnit.unit
  have e : (sHom line (telescope Test.maps)).map (𝟙 ⦋1⦌).op x = x := by
    rw [op_id,FunctorToTypes.map_id_apply]
  change (sHomComp line line (telescope Test.maps)).app (op ⦋1⦌)
    (y,(sHom line (telescope Test.maps)).map (𝟙 ⦋1⦌).op x) = x
  rw [e]
  exact congrFun (NatTrans.congr_app (e_id_comp SSet line (telescope Test.maps)) (op ⦋1⦌)) x

theorem regression :
    EquivMap ((signed Test.maps line).compare (sHom line (telescope Test.maps))) ∧
    Test.coeff i (observed i) = -1 ∧
    ¬ ∃ x, (sHom line (telescope Test.maps)).σ 0 x = observed i := by
  letI : SSet.KanComplex (sHom line (telescope Test.maps)) := mappingModule_kan ℚ line (telescope Test.maps)
  rw [reads]
  exact ⟨signed_equiv Test.maps line (Compact.Example.line_good 0) (sHom line (telescope Test.maps)),Test.trace i,Test.moving i⟩
end Example

end GLCFoundations.Spaces.Straight
