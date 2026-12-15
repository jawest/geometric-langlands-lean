import GLCAlexanderWhitneyOplax
import GLCMappingSimplicial

/-!
# The Alexander–Whitney mate on inverse Dold–Kan

The adjunction N ⊣ Γ turns the oplax maps of normalization into lax
maps on Γ. Normalizing the tensorator and applying the counit recovers
the Alexander–Whitney cuts, followed by the two factor counits.
-/

open CategoryTheory MonoidalCategory AlgebraicTopology
open Functor.LaxMonoidal
set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations.AlexanderWhitney

variable (R : Type u) [CommRing R]

/-- The adjunction of the abelian Dold–Kan equivalence, with the left
functor written as the normalized Moore functor carrying Alexander–Whitney. -/
abbrev normalizationAdjunction :
    normalizedMooreComplex (ModuleCat.{u} R) ⊣ Abelian.DoldKan.Γ :=
  (Abelian.DoldKan.equivalence (A := ModuleCat.{u} R)).toAdjunction

/-- The right adjoint inherits the lax unit and tensorator with their
naturality, associativity and both unit laws. -/
scoped instance gammaLax :
    (Abelian.DoldKan.Γ (A := ModuleCat.{u} R)).LaxMonoidal :=
  (normalizationAdjunction R).rightAdjointLaxMonoidal

scoped instance adjunctionMonoidal : (normalizationAdjunction R).IsMonoidal where
  leftAdjoint_ε := rfl
  leftAdjoint_μ _ _ := rfl

/-- Normalization followed by the counit recovers the original unit map. -/
theorem gammaUnit_normalized :
    (normalizedMooreComplex _).map (ε (Abelian.DoldKan.Γ (A := ModuleCat.{u} R))) ≫
      (normalizationAdjunction R).counit.app (totalUnit R) = (unitIso R).hom :=
  (normalizationAdjunction R).map_ε_comp_counit_app_unit

variable {R} (K L : ChainComplex (ModuleCat.{u} R) ℕ)

/-- The lax tensorator points from Γ K ⊗ Γ L to Γ (K ⊗ L). -/
abbrev gammaTensorator :
    pointwise (Abelian.DoldKan.Γ.obj K) (Abelian.DoldKan.Γ.obj L) ⟶
      Abelian.DoldKan.Γ.obj (totalTensor K L) :=
  μ Abelian.DoldKan.Γ K L

theorem gammaTensorator_mate :
    gammaTensorator K L = (normalizationAdjunction R).homEquiv _ _
      (chainMap (Abelian.DoldKan.Γ.obj K) (Abelian.DoldKan.Γ.obj L) ≫
        totalTensorMap ((normalizationAdjunction R).counit.app K)
          ((normalizationAdjunction R).counit.app L)) := rfl

theorem gammaTensorator_normalized :
    (normalizedMooreComplex _).map (gammaTensorator K L) ≫
        (normalizationAdjunction R).counit.app (totalTensor K L) =
      chainMap (Abelian.DoldKan.Γ.obj K) (Abelian.DoldKan.Γ.obj L) ≫
        totalTensorMap ((normalizationAdjunction R).counit.app K)
          ((normalizationAdjunction R).counit.app L) :=
  (normalizationAdjunction R).map_μ_comp_counit_app_tensor K L

theorem gammaTensorator_naturality {K' L' : ChainComplex (ModuleCat.{u} R) ℕ}
    (f : K ⟶ K') (g : L ⟶ L') :
    pointwiseMap _ _ (Abelian.DoldKan.Γ.map f) (Abelian.DoldKan.Γ.map g) ≫
        gammaTensorator K' L' =
      gammaTensorator K L ≫ Abelian.DoldKan.Γ.map (totalTensorMap f g) :=
  μ_natural Abelian.DoldKan.Γ f g

/-- Each normalized coordinate is the original cut, transported along the
Dold–Kan counit in each variable. -/
theorem gammaTensorator_coordinate {p q n : ℕ} (h : p + q = n) :
    ((normalizedMooreComplex _).map (gammaTensorator K L) ≫
      (normalizationAdjunction R).counit.app (totalTensor K L)).f n ≫ coordinate K L h =
    normalizedCut (Abelian.DoldKan.Γ.obj K) (Abelian.DoldKan.Γ.obj L) h ≫
      (((normalizationAdjunction R).counit.app K).f p ⊗
        ((normalizationAdjunction R).counit.app L).f q) := by
  erw [gammaTensorator_normalized, HomologicalComplex.comp_f, Category.assoc,
    coordinate_naturality, ← Category.assoc, chainMap_coordinate]

/-- The normalized edge corresponding to an element of the degree-one module. -/
def gammaEdge (x : K.X 1) : (chains (Abelian.DoldKan.Γ.obj K)).X 1 :=
  (((Abelian.DoldKan.equivalence (A := ModuleCat.{u} R)).counitIso.app K).inv.f 1).hom x

theorem gammaEdge_counit (x : K.X 1) :
    (((normalizationAdjunction R).counit.app K).f 1).hom (gammaEdge K x) = x :=
  congrArg (fun f => ModuleCat.Hom.hom f x)
    (HomologicalComplex.congr_hom
      ((Abelian.DoldKan.equivalence (A := ModuleCat.{u} R)).counitIso.app K).inv_hom_id 1)

/-- A normalized two-simplex built from the two oppositely degenerate edges. -/
def gammaMixed (x : K.X 1) (y : L.X 1) :
    (chains (pointwise (Abelian.DoldKan.Γ.obj K) (Abelian.DoldKan.Γ.obj L))).X 2 :=
  let X := Abelian.DoldKan.Γ.obj K
  let Y := Abelian.DoldKan.Γ.obj L
  normalizedPair X Y ((X.σ 1).hom ((includeN X 1).hom (gammaEdge K x)))
    ((Y.σ 0).hom ((includeN Y 1).hom (gammaEdge L y)))

open scoped TensorProduct in
theorem gammaTensorator_mixed (x : K.X 1) (y : L.X 1) :
    (((normalizedMooreComplex _).map (gammaTensorator K L) ≫
      (normalizationAdjunction R).counit.app (totalTensor K L)).f 2 ≫
        coordinate K L (show 1 + 1 = 2 from rfl)).hom (gammaMixed K L x y) =
      x ⊗ₜ[R] y := by
  rw [gammaTensorator_coordinate, ModuleCat.hom_comp, LinearMap.comp_apply]
  unfold gammaMixed
  dsimp only
  rw [normalizedCut_mixed]
  exact congrArg₂ (fun a b => a ⊗ₜ[R] b) (gammaEdge_counit K x) (gammaEdge_counit L y)

section Mapping

variable (R) {A : Type v} [Category.{u} A] [Preadditive A] [Linear R A]
  (P Q : (CochainComplex A ℤ)ᵒᵖ × CochainComplex A ℤ)

/-- The tensorator on a pair of actual simplicial mapping modules.
Its target uses the total tensor of the two good truncations. -/
abbrev mappingTensorator :
    pointwise ((simplicialMapping R).obj P) ((simplicialMapping R).obj Q) ⟶
      Abelian.DoldKan.Γ.obj (totalTensor ((mappingChains R).obj P) ((mappingChains R).obj Q)) :=
  gammaTensorator ((mappingChains R).obj P) ((mappingChains R).obj Q)

/-- Naturality for ordinary maps in both pairs of input complexes. -/
theorem mappingTensorator_naturality {P' Q' : (CochainComplex A ℤ)ᵒᵖ × CochainComplex A ℤ}
    (f : P ⟶ P') (g : Q ⟶ Q') :
    pointwiseMap _ _ ((simplicialMapping R).map f) ((simplicialMapping R).map g) ≫
        mappingTensorator R P' Q' =
      mappingTensorator R P Q ≫ Abelian.DoldKan.Γ.map
        (totalTensorMap ((mappingChains R).map f) ((mappingChains R).map g)) :=
  gammaTensorator_naturality _ _ ((mappingChains R).map f) ((mappingChains R).map g)

/-- Normalization recovers the cuts using the existing comparison with
the two good truncations. -/
theorem mappingTensorator_coordinate {p q n : ℕ} (h : p + q = n) :
    ((normalizedMooreComplex _).map (mappingTensorator R P Q) ≫
      (normalizationAdjunction R).counit.app _).f n ≫
        coordinate ((mappingChains R).obj P) ((mappingChains R).obj Q) h =
    normalizedCut ((simplicialMapping R).obj P) ((simplicialMapping R).obj Q) h ≫
      (((simplicialMappingNormalization R).hom.app P).f p ⊗
        ((simplicialMappingNormalization R).hom.app Q).f q) :=
  gammaTensorator_coordinate _ _ h

end Mapping
end GLCFoundations.AlexanderWhitney
