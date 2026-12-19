import GLCChartColimitSigned
import GLCChartColimitRecover
import GLCChartColimitField
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ChartColimit
open CoherentNerve CoherentNerve.Cocones Assembly
open Span.Under (RightInitial)
open Cylinder (Witness)
open FilteredField
open Lifting (BeforeLast)
variable {S X Y K L : SSet.{u+1}} {k : Type u} [Field k]

open scoped LinearPost FieldStages.Weights
open LinearPost
open FieldStages.Weights (Ch ambient)
open Spaces (applyCone)
open MonoidalCategory
open PairRect (atTime)
variable {F : Type} [Field F] {J : Type} {G : shape (Index J) ⟶ ambient F}
local notation "N" => LinearPost.nerve F

/-- One replacement works for the comparison of full cocone categories
and the mixed simplices at every label. -/
theorem resolve_field (A : Ch F) (z : ConeData G 0) :
    let c := (chart J).reach (image A z)
    ∃ (p : BranchRect.Steps (BranchRect.input c)) (M : BranchRect.K J ⟶ mixed N 2)
      (H : BranchRect.K J ⊗ Δ[1] ⟶ mixed N 1),
      M ≫ reindex N (SimplexCategory.δ (0 : Fin 3)) = c.cells ∧
      atTime _ 1 ≫ H = M ≫ reindex N (SimplexCategory.δ (1 : Fin 3)) ∧
      atTime _ 0 ≫ H = (recovered p).cells ∧
      H ≫ apex N 1 = Cocones.fixed _ (edge p.h) ∧
      (N).δ 0 c.tip = CoherentNerve.vertex p.D ∧
      (IsColimitVertex (G ≫ Spaces.toSpaces A) (applyCone (Spaces.toSpaces A) z) ↔
        IsColimitVertex (strictD p ≫ toKan F) (applyCone (toKan F) (cone p))) := by
  obtain ⟨p,M,H,a,_,b,e,v,t,_⟩ := replacement ((chart J).reach (image A z))
  exact ⟨p,M,H,a,b,e,v,t,field_iff A z p⟩

end GLCFoundations.ChartColimit
