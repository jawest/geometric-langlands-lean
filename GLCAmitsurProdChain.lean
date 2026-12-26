import GLCAmitsurDGSpace
import GLCMappingChainsComp

/-! The transferred product on normalized Moore chains. The later
arrow is the first tensor factor. This product factors through the
strict dg model, with the same signed tensor differential. -/
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial Opposite
open GLCAmitsurRoof GLCAmitsurLong GLCFoundations
open GLCFoundations.AlexanderWhitney
open GLCAmitsurDG hiding project
open scoped TensorProduct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 230000
namespace GLCAmitsurProd

open HomologicalComplex
open CategoryTheory.Abelian.DoldKan (N)

local instance {R : Type u} [CommRing R] : (curriedTensor (ModuleCat.{u} R)).Additive where
  map_add := by
    intro A B f g
    apply NatTrans.ext
    funext Z
    exact MonoidalPreadditive.add_whiskerRight f g

local instance {R : Type u} [CommRing R] (A : ModuleCat.{u} R) :
    ((curriedTensor (ModuleCat R)).obj A).Additive :=
  inferInstanceAs (tensorLeft A).Additive

theorem pair_split {R : Type u} [CommRing R]
    {K L M W : ChainComplex (ModuleCat.{u} R) ℕ}
    {a : K ⟶ L} {b : M ⟶ W} {c : L ⟶ K} {d : W ⟶ M}
    (r : a ≫ c = 𝟙 K) (s : b ≫ d = 𝟙 M) :
    totalTensorMap a b ≫ totalTensorMap c d = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [comp_f,id_f]
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  change p + q = n at h
  change summand K M h ≫ _ = summand K M h ≫ _
  have ha : a.f p ≫ c.f p = 𝟙 _ := HomologicalComplex.congr_hom r p
  have hb : b.f q ≫ d.f q = 𝟙 _ := HomologicalComplex.congr_hom s q
  rw [← Category.assoc,summand_naturality,Category.assoc,summand_naturality,
    ← Category.assoc,← tensor_comp,ha,hb,tensor_id,Category.id_comp,Category.comp_id]

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (E F G : ZCh A) [E.IsStrictlyGE 0] [F.IsStrictlyGE 0] [G.IsStrictlyGE 0]
variable (ε : B →ₗ[A] A) (hε : ε 1 = 1)

abbrev put (E F : ZCh A) [F.IsStrictlyGE 0] (B : Type u) [CommRing B] [Algebra A B] :=
  N.map (embed E F B)

abbrev get (E F : ZCh A) [E.IsStrictlyGE 0] [F.IsStrictlyGE 0] (ε : B →ₗ[A] A) :=
  N.map (GLCAmitsurDG.project E F ε)

include hε in
theorem put_get : put E F B ≫ get E F ε = 𝟙 _ := by
  rw [put,get,← N.map_comp,split _ _ ε hε,N.map_id]

def product : totalTensor (normalized F G B) (normalized E F B) ⟶ normalized E G B :=
  totalTensorMap (get F G ε) (get E F ε) ≫ normalizedMappingComp A E F G ≫ put E G B

include hε in
theorem product_get :
    product E F G ε ≫ get E G ε =
      totalTensorMap (get F G ε) (get E F ε) ≫ normalizedMappingComp A E F G := by
  rw [product,Category.assoc,Category.assoc,put_get _ _ ε hε]
  erw [Category.comp_id]

include hε in
theorem product_put :
    totalTensorMap (put F G B) (put E F B) ≫ product E F G ε =
      normalizedMappingComp A E F G ≫ put E G B := by
  rw [product,← Category.assoc,pair_split (put_get F G ε hε) (put_get E F ε hε),Category.id_comp]

abbrev input (E F : ZCh A) [F.IsStrictlyGE 0] (B : Type u) [CommRing B] [Algebra A B] :
    mappingChainObj A E F ⟶ normalized E F B := (mappingChainIso A E F).inv ≫ put E F B

abbrev output (E F : ZCh A) [E.IsStrictlyGE 0] [F.IsStrictlyGE 0] (ε : B →ₗ[A] A) :
    normalized E F B ⟶ mappingChainObj A E F := get E F ε ≫ (mappingChainIso A E F).hom

include hε in
theorem product_strict :
    totalTensorMap (mappingChainIso A F G).inv (mappingChainIso A E F).inv ≫
      totalTensorMap (put F G B) (put E F B) ≫ product E F G ε ≫ output E G ε =
        mappingChainsComp A E F G := by
  rw [← Category.assoc _ (product E F G ε),product_put _ _ _ ε hε,output,
    Category.assoc,← Category.assoc (put _ _ _),put_get _ _ ε hε,Category.id_comp,
    normalizedMappingComp_compare]

end GLCAmitsurProd
