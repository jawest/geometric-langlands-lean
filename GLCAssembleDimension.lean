import GLCAssembleEnds

/-! # Dimension bound on the nondegenerate simplices of a simplicial boundary -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {n m : ℕ} {X Y B S P T : SSet.{u}}

open scoped Classical
open Cylinder (Cell)
open Cylinder.Part (enlarge)
variable {K : SSet.{u}} {A : K.Subcomplex} {t : SimplexCategoryᵒᵖ}

def rimFun (x : (∂Δ[n] : SSet.{u}) _⦋m⦌) : Fin (m+1) → Fin (n+1) :=
  x.val.down.toOrderHom

theorem rim_finite (m n : ℕ) : Finite ((∂Δ[n] : SSet.{u}).nonDegenerate m) := by
  apply Finite.of_injective (fun x => rimFun x.val)
  intro x y e
  apply Subtype.ext
  apply Subtype.ext
  apply ULift.ext
  change (x.val.val.down : ⦋m⦌ ⟶ ⦋n⦌) = y.val.val.down
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ e)

theorem rim_inj (x : (∂Δ[n] : SSet.{u}).nonDegenerate m) :
    Function.Injective (rimFun x.val) := by
  cases m with
  | zero => exact fun {_ _} _ => Subsingleton.elim (α := Fin 1) _ _
  | succ m =>
    apply Classical.byContradiction
    intro h
    obtain ⟨i,f,e⟩ := SimplexCategory.eq_σ_comp_of_not_injective x.val.val.down h
    let R : SSet.{u} := ∂Δ[n]
    have q : x.val = R.σ i (R.δ i.castSucc x.val) := by
      apply Subtype.ext
      apply ULift.ext
      change x.val.val.down = SimplexCategory.σ i ≫ SimplexCategory.δ i.castSucc ≫ x.val.val.down
      rw [e,← Category.assoc (SimplexCategory.δ _),SimplexCategory.δ_comp_σ_self,Category.id_comp]
    exact x.property (q.symm ▸ R.σ_mem_degenerate i (R.δ i.castSucc x.val))

theorem rim_bound (m : ℕ) (x : (∂Δ[n] : SSet.{u}).nonDegenerate m) : m < n := by
  have h := Fintype.card_le_of_injective _ (rim_inj x)
  simp only [Fintype.card_fin] at h
  have ne : m ≠ n := by
    intro e
    have t := (Fintype.bijective_iff_injective_and_card (rimFun x.val)).mpr
      ⟨rim_inj x,by simp [e]⟩
    exact x.val.property t.2
  omega

end GLCFoundations.CoherentNerve.Cocones.Assembly
