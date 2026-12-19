import GLCSpaceBridgePrism
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Fixed
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem
open Spaces (Kan)
variable {J : Type u} [SmallCategory J] {D : J ⥤ Ch k}
open SpaceBridge
open MonoidalCategory
open CoherentNerve.Span (reverse)
variable {B S : SSet.{u+1}} {p : B ⟶ S} {q : B _⦋0⦌}
open Span.Under (Fan)
open Assembly (relative_fan)
open Assembly.Frame (one_horn zero_horn)

theorem reflexive (X : SSet.{u+1}) (x : X _⦋0⦌) (i : Fin 2) : X.δ i (X.σ 0 x) = x := by
  fin_cases i
  · exact congrFun (X.δ_comp_σ_self (i := (0 : Fin 1))) x
  exact congrFun (X.δ_comp_σ_succ (i := (0 : Fin 1))) x

theorem face0 (X : SSet.{u+1}) (f : X _⦋1⦌) (i : Fin 3) :
    X.δ i (X.σ 0 f) = if i = 2 then X.σ 0 (X.δ 1 f) else f := by
  fin_cases i
  · exact congrFun (X.δ_comp_σ_self (i := (0 : Fin 2))) _
  · exact congrFun (X.δ_comp_σ_succ (i := (0 : Fin 2))) _
  exact congrFun (X.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)) _

theorem face1 (X : SSet.{u+1}) (f : X _⦋1⦌) (i : Fin 3) :
    X.δ i (X.σ 1 f) = if i = 0 then X.σ 0 (X.δ 0 f) else f := by
  fin_cases i
  · exact congrFun (X.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide)) _
  · exact congrFun (X.δ_comp_σ_self (i := (1 : Fin 2))) _
  exact congrFun (X.δ_comp_σ_succ (i := (1 : Fin 2))) _

theorem flat (X : SSet.{u+1}) (x : X _⦋0⦌) (i : Fin 3) :
    X.δ i (X.σ 0 (X.σ 0 x)) = X.σ 0 x := by rw [face0,reflexive];simp

theorem swap (X : SSet.{u+1}) (x : X _⦋0⦌) :
    X.σ 1 (X.σ 0 x) = X.σ 0 (X.σ 0 x) := by
  change X.map _ (X.map _ x) = X.map _ (X.map _ x)
  rw [← FunctorToTypes.map_comp_apply,← FunctorToTypes.map_comp_apply,← op_comp,← op_comp]
  apply congrArg (fun θ : ⦋2⦌ ⟶ ⦋0⦌ => X.map θ.op x)
  ext i : 3;exact Subsingleton.elim (α := Fin 1) _ _

theorem flat3 (X : SSet.{u+1}) (x : X _⦋0⦌) (i : Fin 4) :
    X.δ i (X.σ 0 (X.σ 0 (X.σ 0 x))) = X.σ 0 (X.σ 0 x) := by
  change X.map _ (X.map _ (X.map _ (X.map _ x))) = X.map _ (X.map _ x)
  simp only [← FunctorToTypes.map_comp_apply,← op_comp]
  apply congrArg (fun θ : ⦋2⦌ ⟶ ⦋0⦌ => X.map θ.op x)
  ext j : 3;exact Subsingleton.elim (α := Fin 1) _ _

end GLCFoundations.FilteredField.Fixed
