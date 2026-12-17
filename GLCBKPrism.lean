import GLCBKRetraction

/-! # The flag prism over the parameter simplex -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Opposite Simplicial MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.BK
open scoped Classical
open SimplicialModule Outgoing MappingFiber PathExtension
variable {L : Type u} (s : Finset L)
variable {m n : SimplexCategoryᵒᵖ}

abbrev time (n : SimplexCategoryᵒᵖ) := (Δ[1] : SSet.{u}).obj n

def prism (τ : time.{u} n) : flags s ⊗ param n ⟶ flags s ⊗ param n where
  app t p := (slide s p.1 ((SSet.yonedaEquiv.symm τ).app t p.2),p.2)
  naturality := by
    intro i j θ
    funext p
    apply Prod.ext
    · change slide s ((flags s).map θ p.1)
        ((SSet.yonedaEquiv.symm τ).app j ((param n).map θ p.2)) =
        (flags s).map θ (slide s p.1 ((SSet.yonedaEquiv.symm τ).app i p.2))
      rw [FunctorToTypes.naturality]
      exact FunctorToTypes.naturality _ _ (contract s) θ (p.1,_)
    · rfl

theorem prism_natural (θ : n ⟶ m) (τ : time.{u} n) :
    prism s ((Δ[1] : SSet.{u}).map θ τ) ≫ (flags s ◁ SSet.stdSimplex.map θ.unop) =
      (flags s ◁ SSet.stdSimplex.map θ.unop) ≫ prism s τ := by
  apply NatTrans.ext
  funext t p
  apply Prod.ext
  · exact congrArg (slide s p.1)
      (FunctorToTypes.map_comp_apply (Δ[1] : SSet.{u}) θ p.2.down.op τ).symm
  · rfl

theorem prism_start (n : SimplexCategoryᵒᵖ) :
    prism s (SSet.stdSimplex.const 1 0 n) = 𝟙 _ := by
  apply NatTrans.ext
  funext t p
  exact Prod.ext (start s p.1) rfl

theorem prism_end {Y : SSet.{u}} (f : flags s ⊗ param n ⟶ Y) :
    prism s (SSet.stdSimplex.const 1 1 n) ≫ f =
      snd _ _ ≫ SSet.yonedaEquiv.symm (f.app n (tip s n,ULift.up (𝟙 _))) := by
  apply NatTrans.ext
  funext t p
  change f.app t (slide s p.1 (SSet.stdSimplex.const 1 1 t),p.2) =
    Y.map p.2.down.op (f.app n (tip s n,ULift.up (𝟙 _)))
  rw [finish,← FunctorToTypes.naturality]
  change _ = f.app t (tip s t,ULift.up (p.2.down ≫ 𝟙 _))
  rw [comp_id]
  rfl

theorem prism_snd (τ : time.{u} n) :
    prism s τ ≫ snd _ _ = snd (flags s) (param n) := rfl

theorem prism_tip (τ : time.{u} n) :
    (prism s τ).app n (tip s n,ULift.up (𝟙 _)) = (tip s n,ULift.up (𝟙 _)) :=
  Prod.ext (fixed s _) rfl

end GLCFoundations.FieldStages.BK
