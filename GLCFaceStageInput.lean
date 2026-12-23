import GLCFaceRecoverDiagram

open CategoryTheory
open scoped TensorProduct
namespace GLCFaceStageInput
open GLCSimplexFaces GLCAmitsurCohomologyRows GLCAmitsurTotalNaturality
open GLCAmitsurCanonicalFunctor GLCAmitsurCanonicalDiagram
open GLCFaceStageLift GLCFaceStageExtension GLCFaceStageCartesian
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {U V : Faces ⥤ Complex A} {D E : Diagram A B}

theorem lifted_square (τ : U ⟶ V) (f : D ⟶ E)
    (η : CoefficientCone U D) (θ : CoefficientCone V E)
    (h : ∀ p, τ.app (level p) ≫ θ.app p = η.app p ≫ f.comp p) :
    (twistMap (B := B) τ : twist (B := B) U ⟶ twist (B := B) V) ≫
        (lift θ : twist (B := B) V ⟶ E) =
      (lift η : twist (B := B) U ⟶ D) ≫ f := by
  apply GLCAmitsurTotalNaturality.map_ext
  intro p
  change coeffMap (B := B) (τ.app (level p)) p ≫ liftAtStage θ p =
    liftAtStage η p ≫ f.comp p
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro b x
  change liftAt θ p q (b ⊗ₜ[A] (τ.app (level p)).f q x) =
    (f.comp p).f q (liftAt η p q (b ⊗ₜ[A] x))
  rw [liftAt_tmul, liftAt_tmul]
  have h₁ := DFunLike.congr_fun
    (congrArg (fun g => (g.f q).hom) (h p)) x
  have h₂ := DFunLike.congr_fun
    (congrArg (fun g => (g.f q).hom) (f.action_comm p b)) ((η.app p).f q x)
  change (θ.app p).f q ((τ.app (level p)).f q x) = (f.comp p).f q ((η.app p).f q x) at h₁
  change (f.comp p).f q ((D.action p b).f q ((η.app p).f q x)) =
    (E.action p b).f q ((f.comp p).f q ((η.app p).f q x)) at h₂
  rw [h₁,h₂]

theorem augmented_square {T W : Complex A} (τ : U ⟶ V) (g : T ⟶ W)
    (ε : U ⟶ (CategoryTheory.Functor.const Faces).obj T)
    (δ : V ⟶ (CategoryTheory.Functor.const Faces).obj W)
    (h : ∀ i, τ.app i ≫ δ.app i = ε.app i ≫ g) :
    (twistMap (B := B) τ : twist (B := B) U ⟶ twist (B := B) V) ≫
        (augmentedTwist (B := B) V δ : twist (B := B) V ⟶ diagram (B := B) W) =
      @CategoryStruct.comp (Diagram A B) _ (twist (B := B) U)
        (diagram (B := B) T) (diagram (B := B) W)
        (augmentedTwist (B := B) U ε) (canonicalMap (B := B) g) := by
  apply GLCAmitsurTotalNaturality.map_ext
  intro p
  change coeffMap (B := B) (τ.app (level p)) p ≫ coeffMap (B := B) (δ.app (level p)) p =
    coeffMap (B := B) (ε.app (level p)) p ≫ coeffMap (B := B) g p
  rw [coeffMap_comp, coeffMap_comp, h]

end
end GLCFaceStageInput
