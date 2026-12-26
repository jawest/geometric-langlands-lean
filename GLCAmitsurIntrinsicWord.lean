import GLCAmitsurIntrinsicAssoc

/-! The actual word modules with their intrinsic simplicial maps.
The ordinary Moore normalization counits make the Alexander–Whitney
comparison explicit. -/
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial Opposite
open scoped TensorProduct
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 180000
noncomputable section
universe u v
namespace GLCAmitsurIntrinsic
open GLCFoundations GLCFoundations.AlexanderWhitney GLCFoundations.TruncatedHom

open GLCAmitsurLong GLCAmitsurRoof GLCAmitsurWord GLCAmitsurCup

variable {A : Type u} [CommRing A] (B : Type u) [CommRing B] [Algebra A B]
variable (E F G H : ZCh A)

abbrev good := (wordProduct E F B).truncLE' ComplexShape.embeddingDownNat

def intrinsic : totalTensor (good B F G) (good B E F) ⟶ good B E G :=
  TruncatedHom.comp (model A B) E F G

theorem intrinsic_read {p q n : ℕ} (h : p+q = n)
    (g : (good B F G).X p) (f : (good B E F).X q) :
    ((summand (good B F G) (good B E F) h ≫ (intrinsic B E F G).f n ≫
      TruncatedHom.read (wordProduct E G B) n).hom (g ⊗ₜ[A] f)).val =
      cup (oddD (-(p:ℤ))) (-(q:ℤ))
        (((TruncatedHom.read (wordProduct F G B) p).hom g).val)
        (((TruncatedHom.read (wordProduct E F B) q).hom f).val) := by
  exact congrArg (fun v : productPart B (portion E) (portion G) (-(n:ℤ)) => v.val)
    (degree_tmul (model A B) E F G h g f)

def wordComp :
    pointwise (simplicialWord F G B) (simplicialWord E F B) ⟶ simplicialWord E G B :=
  compose (model A B) E F G

def wordId : pointwiseUnit A ⟶ simplicialWord E E B := simpId (model A B) E

abbrev counit : normalized E F B ⟶ good B E F :=
  (normalizationAdjunction A).counit.app (good B E F)

theorem word_normalized :
    Abelian.DoldKan.N.map (wordComp B E F G) ≫ counit B E G =
      chainMap (simplicialWord F G B) (simplicialWord E F B) ≫
        totalTensorMap (counit B F G) (counit B E F) ≫ intrinsic B E F G :=
  normalized_comp (model A B) E F G

theorem word_left :
    pointwiseMap _ _ (wordId B F) (𝟙 (simplicialWord E F B)) ≫ wordComp B E F F =
      (pointwiseLeft (simplicialWord E F B)).hom :=
  compose_leftId (model A B) E F

theorem word_right :
    pointwiseMap _ _ (𝟙 (simplicialWord E F B)) (wordId B E) ≫ wordComp B E E F =
      (pointwiseRight (simplicialWord E F B)).hom :=
  compose_rightId (model A B) E F

theorem word_assoc :
    pointwiseMap _ _ (wordComp B F G H) (𝟙 (simplicialWord E F B)) ≫ wordComp B E F H =
      (pointwiseAssoc (simplicialWord G H B) (simplicialWord F G B)
        (simplicialWord E F B)).hom ≫
      pointwiseMap _ _ (𝟙 (simplicialWord G H B)) (wordComp B E F G) ≫ wordComp B E G H :=
  compose_assoc (model A B) E F G H

theorem word_identity :
    (topRead (model A B) E E 0).hom (((wordId B E).app (op ⦋0⦌)).hom (1 : A)) =
      GLCAmitsurWordDG.identity B (portion E) := by
  exact (congrArg (topRead (model A B) E E 0).hom (simpId_one (model A B) E 0)).trans
    (read_identityZero (model A B) E)

end GLCAmitsurIntrinsic
