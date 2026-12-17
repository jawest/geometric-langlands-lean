import GLCTelUnique
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
open Sums
open PathExtension EndpointPath
variable {f : X ⟶ Y}
open scoped ZeroObject

namespace Panel
variable (x : Cell a X)

theorem lower (i : Fin (n+1)) :
    (SimplexCategory.σ (0 : Fin (n+1))).toOrderHom i.succ = i :=
  congrArg (fun f : ⦋n⦌ ⟶ ⦋n⦌ => f.toOrderHom i)
    (SimplexCategory.δ_comp_σ_self (i := (0 : Fin (n+1))))

def flat : Panel a (𝟙 X) where
  val := pad x.val
  front := by
    rw [ConeRotation.identity_edge]
    change (ambient k).map (base n).op ((ambient k).map (SimplexCategory.σ 0).op _) = _
    have e : base n ≫ SimplexCategory.σ 0 = SimplexCategory.σ 0 ≫ Cocones.front 0 n := by
      ext i : 3
      fin_cases i <;> rfl
    rw [← FunctorToTypes.map_comp_apply,← op_comp,e,op_comp,FunctorToTypes.map_comp_apply,
      (source_of x.val).mpr x.base]
    rfl
  tail := by
    change (ambient k).map (tailBlock n).op ((ambient k).map (SimplexCategory.σ 0).op _) = _
    have e : tailBlock n ≫ SimplexCategory.σ 0 = SimplexCategory.δ 0 := by
      ext i : 3
      exact lower i.succ
    rw [← FunctorToTypes.map_comp_apply,← op_comp,e]
    exact x.tail

theorem flat_col : (flat x).col = x := Cell.ext tail_pad
theorem flat_diag : (flat x).diag = x := by
  apply Cell.ext
  change (ambient k).map (seam n).op ((ambient k).map (SimplexCategory.σ 0).op _) = _
  have e : seam n ≫ SimplexCategory.σ 0 = 𝟙 _ := by
    ext i : 3
    induction i using Fin.cases
    · rfl
    rename_i i
    exact lower i.succ
  rw [← FunctorToTypes.map_comp_apply,← op_comp,e,op_id,FunctorToTypes.map_id_apply]

theorem flat_pull (θ : ⦋m⦌ ⟶ ⦋n⦌) : flat (x.pull θ) = (flat x).pull θ := by
  apply Panel.ext
  change (ambient k).map (SimplexCategory.σ 0).op ((ambient k).map (Span.shift θ).op _) =
    (ambient k).map (Span.shift (Span.shift θ)).op ((ambient k).map (SimplexCategory.σ 0).op _)
  have e : SimplexCategory.σ 0 ≫ Span.shift θ =
      Span.shift (Span.shift θ) ≫ SimplexCategory.σ 0 := by
    ext i : 3
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      change (Span.shift θ).toOrderHom ((SimplexCategory.σ _).toOrderHom i.succ) =
        (SimplexCategory.σ 0).toOrderHom ((Span.shift θ).toOrderHom i).succ
      rw [lower,lower]
  rw [← FunctorToTypes.map_comp_apply,← op_comp,e,op_comp,FunctorToTypes.map_comp_apply]
end Panel

end GLCFoundations.FieldStages.Weights.Telescope
