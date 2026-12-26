import GLCAmitsurProdChain
import GLCAlexanderWhitneyGamma

/-! Apply the Alexander–Whitney mate and compose after projection.
Normalization is the Alexander–Whitney chain map followed by the
transferred product. No invertibility of the tensorator is needed. -/
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial Opposite
open GLCAmitsurRoof GLCAmitsurLong GLCFoundations
open GLCFoundations.AlexanderWhitney
open GLCAmitsurDG hiding project
open scoped TensorProduct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 230000
namespace GLCAmitsurProd

open CategoryTheory.Abelian.DoldKan (N)

theorem point_split {R : Type u} [CommRing R] {K L M W : GLCDKFree.SM R}
    {a : K ⟶ L} {b : M ⟶ W} {c : L ⟶ K} {d : W ⟶ M}
    (r : a ≫ c = 𝟙 K) (s : b ≫ d = 𝟙 M) :
    pointwiseMap K M a b ≫ pointwiseMap L W c d = 𝟙 _ := by
  apply NatTrans.ext
  funext t
  change (a.app t ⊗ b.app t) ≫ (c.app t ⊗ d.app t) = 𝟙 _
  rw [← tensor_comp,show a.app t ≫ c.app t = 𝟙 _ from NatTrans.congr_app r t,
    show b.app t ≫ d.app t = 𝟙 _ from NatTrans.congr_app s t,tensor_id]

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (E F G : ZCh A) [E.IsStrictlyGE 0] [F.IsStrictlyGE 0] [G.IsStrictlyGE 0]
variable (ε : B →ₗ[A] A) (hε : ε 1 = 1)

def dgComp : pointwise (dg F G) (dg E F) ⟶ dg E G :=
  gammaTensorator (mappingChainObj A F G) (mappingChainObj A E F) ≫
    Abelian.DoldKan.Γ.map (mappingChainsComp A E F G)

theorem mate {R : Type u} [CommRing R]
    {K L M : ChainComplex (ModuleCat.{u} R) ℕ} (a : totalTensor K L ⟶ M) :
    (normalizedMooreComplex _).map (gammaTensorator K L ≫ Abelian.DoldKan.Γ.map a) ≫
        (normalizationAdjunction R).counit.app M =
      chainMap (Abelian.DoldKan.Γ.obj K) (Abelian.DoldKan.Γ.obj L) ≫
        totalTensorMap ((normalizationAdjunction R).counit.app K)
          ((normalizationAdjunction R).counit.app L) ≫ a := by
  let c := (normalizationAdjunction R).counit
  have e : (normalizedMooreComplex _).map (Abelian.DoldKan.Γ.map a) ≫ c.app M =
      c.app (totalTensor K L) ≫ a := c.naturality a
  rw [CategoryTheory.Functor.map_comp,Category.assoc,e,← Category.assoc,
    gammaTensorator_normalized,Category.assoc]

omit [E.IsStrictlyGE 0] [F.IsStrictlyGE 0] [G.IsStrictlyGE 0] in
theorem dgComp_normal :
    N.map (dgComp E F G) =
      chainMap (dg F G) (dg E F) ≫ normalizedMappingComp A E F G := by
  apply (cancel_mono (mappingChainIso A E G).hom).mp
  rw [normalizedMappingComp,Category.assoc,Category.assoc,Category.assoc,
    Iso.inv_hom_id,Category.comp_id]
  exact mate (mappingChainsComp A E F G)

def compose : pointwise (simplicialWord F G B) (simplicialWord E F B) ⟶
    simplicialWord E G B :=
  pointwiseMap _ _ (GLCAmitsurDG.project F G ε) (GLCAmitsurDG.project E F ε) ≫
    dgComp E F G ≫ embed E G B

include hε in
theorem compose_project :
    compose E F G ε ≫ GLCAmitsurDG.project E G ε =
      pointwiseMap _ _ (GLCAmitsurDG.project F G ε) (GLCAmitsurDG.project E F ε) ≫
        dgComp E F G := by
  rw [compose,Category.assoc,Category.assoc,split _ _ ε hε,Category.comp_id]

include hε in
theorem compose_embed :
    pointwiseMap _ _ (embed F G B) (embed E F B) ≫ compose E F G ε =
      dgComp E F G ≫ embed E G B := by
  rw [compose,← Category.assoc,point_split (split F G ε hε) (split E F ε hε),Category.id_comp]

theorem compose_normal :
    N.map (compose E F G ε) = chainMap (simplicialWord F G B) (simplicialWord E F B) ≫
      product E F G ε := by
  rw [compose,N.map_comp,N.map_comp,dgComp_normal,Category.assoc (chainMap _ _)
    (normalizedMappingComp _ _ _ _) (N.map _)]
  have e : N.map (pointwiseMap _ _ (GLCAmitsurDG.project F G ε)
      (GLCAmitsurDG.project E F ε)) ≫ chainMap (dg F G) (dg E F) =
      chainMap (simplicialWord F G B) (simplicialWord E F B) ≫
        totalTensorMap (get F G ε) (get E F ε) :=
    chainMap_naturality _ _ _ _
  rw [← Category.assoc,e,Category.assoc]
  rfl

end GLCAmitsurProd
