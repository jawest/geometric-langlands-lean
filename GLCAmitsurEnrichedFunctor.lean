import GLCAmitsurEnrichedMap
import GLCAmitsurEnrichedStrict

/-! The word category and its strict simplicially enriched inclusion.
The functional enters only in the objectwise deformation retract. -/
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial Opposite
open scoped TensorProduct
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 180000
noncomputable section
universe u v
namespace GLCAmitsurEnriched
open GLCAmitsurIntrinsic
open GLCFoundations GLCFoundations.AlexanderWhitney GLCFoundations.TruncatedHom

open GLCAmitsurDG GLCAmitsurRoof GLCAmitsurLong

abbrev base (A : Type u) [CommRing A] := enriched (source A)

abbrev words (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :=
  enriched (model A B)

def embedding (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    @EnrichedFunctor (SimplicialObject (ModuleCat.{u} A)) _ _
      (Objects A) (base A) (ZCh A) (words A B) :=
  transport (strictDG A B)

variable {A : Type u} [CommRing A] (B : Type u) [CommRing B] [Algebra A B]

theorem words_hom (E F : ZCh A) : (words A B).Hom E F = simplicialWord E F B := rfl
theorem words_id (E : ZCh A) : (words A B).id E = wordId B E := rfl
theorem words_comp (E F G : ZCh A) :
    (words A B).comp E F G = flipPair (wordComp B E F G) := rfl

variable (E F G : Objects A)
abbrev image : dg E.val F.val ⟶ simplicialWord E.val F.val B :=
  send (strictDG A B) E F

theorem embedding_image :
    @EnrichedFunctor.map (SimplicialObject (ModuleCat.{u} A)) _ _ (Objects A) (base A)
    (ZCh A) (words A B) (embedding A B) E F = image B E F := rfl

theorem image_eq : image B E F = @embed A _ E.val F.val F.property B _ _ := rfl

theorem image_id : (base A).id E ≫ image B E E = wordId B E.val :=
  send_id (strictDG A B) E

theorem image_mul :
    (base A).comp E F G ≫ image B E G =
      pointwiseMap _ _ (image B E F) (image B F G) ≫ (words A B).comp E.val F.val G.val :=
  send_comp (strictDG A B) E F G

theorem hom_deformation (ε : B →ₗ[A] A) (hε : ε 1 = 1) :
    Strong (image B E F) (@GLCAmitsurDG.project A _ B _ _ E.val F.val E.property F.property ε) := by
  letI := E.property
  letI := F.property
  rw [image_eq]
  exact deformation E.val F.val ε hε

end GLCAmitsurEnriched
