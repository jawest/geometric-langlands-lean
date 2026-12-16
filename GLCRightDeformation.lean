import GLCFlagDeformation
import GLCRightRetraction

/-!
# Enriched Hom is a strong deformation retract of the right mapping space

The homotopy is a morphism from the simplicial cylinder. It starts at
the reverse composite, ends at the identity and fixes the enriched image
at every time. It commutes with whiskering at both ends.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations.CoherentNerve.Right.Prism
open PathExtension EndpointPath

variable {K L : SSet.{u}} (R : flags K ⟶ K)

theorem cylinder_start :
    endpoint (model.{u,v}.obj K) 0 ≫ cylinder.{u,v} R =
      SSet.uliftFunctor.map R ≫ SSet.uliftFunctor.map (embed K) := by
  apply NatTrans.ext
  funext s x
  exact congrArg ULift.up (deform_start R x.down)

theorem cylinder_end (h : embed K ≫ R = 𝟙 _) :
    endpoint (model.{u,v}.obj K) 1 ≫ cylinder.{u,v} R = 𝟙 _ := by
  apply NatTrans.ext
  funext s x
  exact congrArg ULift.up (deform_end R h x.down)

theorem cylinder_relative (h : embed K ≫ R = 𝟙 _) :
    (SSet.uliftFunctor.map (embed K) ▷ I) ≫ cylinder.{u,v} R =
      hold _ ≫ SSet.uliftFunctor.map (embed K) := by
  apply NatTrans.ext
  funext s x
  exact congrArg ULift.up (deform_relative (n := s.unop.len) R h x.1.down x.2.down)

theorem cylinder_map {R' : flags L ⟶ L} (f : K ⟶ L) (h : flagsMap f ≫ R' = R ≫ f) :
    (model.{u,v}.map f ▷ I) ≫ cylinder R' = cylinder R ≫ model.map f := by
  apply NatTrans.ext
  funext s x
  exact congrArg ULift.up (deform_map R f h x.1.down x.2.down)

variable {S T : SSet.{max u v}} (e : S ≅ model.{u,v}.obj K)

def transfer : S ⊗ I ⟶ S := (e.hom ▷ I) ≫ cylinder R ≫ e.inv

theorem transfer_start :
    endpoint _ 0 ≫ transfer R e =
      (e.hom ≫ SSet.uliftFunctor.map R) ≫ (SSet.uliftFunctor.map (embed K) ≫ e.inv) := by
  rw [transfer, ← Category.assoc, show endpoint S 0 ≫ (e.hom ▷ I) = e.hom ≫ endpoint _ 0 from rfl,
    Category.assoc, ← Category.assoc (endpoint _ _), cylinder_start, Category.assoc, Category.assoc]

theorem transfer_end (h : embed K ≫ R = 𝟙 _) : endpoint _ 1 ≫ transfer R e = 𝟙 _ := by
  rw [transfer, ← Category.assoc, show endpoint S 1 ≫ (e.hom ▷ I) = e.hom ≫ endpoint _ 1 from rfl,
    Category.assoc, ← Category.assoc (endpoint _ _), cylinder_end R h, Category.id_comp,
    Iso.hom_inv_id]

theorem transfer_relative (h : embed K ≫ R = 𝟙 _) :
    ((SSet.uliftFunctor.map (embed K) ≫ e.inv) ▷ I) ≫ transfer R e =
      hold _ ≫ SSet.uliftFunctor.map (embed K) ≫ e.inv := by
  rw [transfer, ← Category.assoc, ← comp_whiskerRight, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← Category.assoc, cylinder_relative R h, Category.assoc]

theorem transfer_map {R' : flags L ⟶ L} (e' : T ≅ model.{u,v}.obj L)
    (f : K ⟶ L) (h : flagsMap f ≫ R' = R ≫ f) :
    ((e.hom ≫ model.map f ≫ e'.inv) ▷ I) ≫ transfer R' e' =
      transfer R e ≫ e.hom ≫ model.map f ≫ e'.inv := by
  rw [transfer, transfer, ← Category.assoc, ← comp_whiskerRight, Category.assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, comp_whiskerRight, Category.assoc,
    ← Category.assoc (model.map f ▷ I), cylinder_map R f h, Category.assoc,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]

end GLCFoundations.CoherentNerve.Right.Prism

namespace GLCFoundations.ConeTrack
open CoherentNerve.Right SimplicialModule PathExtension EndpointPath

variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (F T : CochainComplex A ℤ) {E U : CochainComplex A ℤ}

def rightDeformation : rightMaps k T F ⊗ I ⟶ rightMaps k T F :=
  Prism.transfer (Integration.retract (mappingModule k F T)) (rightIso k T F)

theorem rightDeformation_start :
    endpoint _ 0 ≫ rightDeformation k F T = fromRight k F T ≫ intoRight k F T :=
  Prism.transfer_start (Integration.retract (mappingModule k F T)) (rightIso k T F)

theorem rightDeformation_end :
    endpoint _ 1 ≫ rightDeformation k F T = 𝟙 _ :=
  Prism.transfer_end _ (rightIso k T F) (Integration.embed_retract (mappingModule k F T))

theorem rightDeformation_relative :
    (intoRight k F T ▷ I) ≫ rightDeformation k F T = hold _ ≫ intoRight k F T :=
  Prism.transfer_relative _ (rightIso k T F) (Integration.embed_retract (mappingModule k F T))

theorem rightDeformation_natural (a : mappingModule k F T ⟶ mappingModule k E U) :
    letI := mappingSimplicialCategory (A := A) k
    let f := changeHom (X := F) (Y := T) (X' := E) (Y' := U) (underlyingMap a)
    (f ▷ I) ≫ rightDeformation k E U = rightDeformation k F T ≫ f :=
  Prism.transfer_map _ (rightIso k T F) (rightIso k U E) (underlyingMap a)
    (Integration.retract_natural _ a)

theorem rightDeformation_whisker (a : E ⟶ F) (b : T ⟶ U) :
    letI := mappingSimplicialCategory (A := A) k
    (CoherentNerve.Right.whisker a b ▷ I) ≫ rightDeformation k E U =
      rightDeformation k F T ≫ CoherentNerve.Right.whisker a b := by
  letI := mappingSimplicialCategory (A := A) k
  rw [CoherentNerve.Right.whisker, ← bothLinear_eq k F T a b]
  exact rightDeformation_natural k F T _

/-- The comparison and its retraction give a simplicial homotopy equivalence
relative to the entire enriched subspace. -/
theorem right_strong_deformation :
    intoRight k F T ≫ fromRight k F T = 𝟙 _ ∧
    endpoint _ 0 ≫ rightDeformation k F T = fromRight k F T ≫ intoRight k F T ∧
    endpoint _ 1 ≫ rightDeformation k F T = 𝟙 _ ∧
    (intoRight k F T ▷ I) ≫ rightDeformation k F T = hold _ ≫ intoRight k F T :=
  ⟨intoRight_fromRight k F T, rightDeformation_start k F T, rightDeformation_end k F T,
    rightDeformation_relative k F T⟩

end GLCFoundations.ConeTrack
