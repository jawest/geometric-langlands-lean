import GLCTrackAction

/-! Target action on the actual right mapping space, including the moving track. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.CoherentThree.Slice
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
open CoherentNerve CochainComplex CochainComplex.HomComplex ConeTrack ConeRotation
variable {k : Type u} [Field k] {A B T P : Ch k} {f : A ⟶ B} {g : B ⟶ T} {l : A ⟶ T}

open HigherRight MonoidalCategory PathExtension EndpointPath
open CoherentNerve.Cocones CoherentNerve.Cocones.Assembly
open CoherentNerve.Span (reverse turn clock)
open SimplicialModule
open FieldStages.Mapping (Space)
variable {K L : SSet.{u+1}}

local instance : SimplicialCategory (Ch k) := mappingSimplicialCategory k
variable {U V W : Ch k} {w : Track f g l}

open CoherentNerve.Right (model)
abbrev post (T : Ch k) (b : U ⟶ V) : R T U ⟶ R T V := FiberCone.rightPush k T b

private theorem cov (T : Ch k) (b : U ⟶ V) :
    underlyingMap (FiberCone.push k T b) = ((sHomFunctor (Ch k)).obj (op T)).map b := by
  rw [← FiberCone.postcomposition]
  rfl

theorem post_id (T U : Ch k) : post T (𝟙 U) = 𝟙 _ := by
  unfold post FiberCone.rightPush
  rw [cov,CategoryTheory.Functor.map_id]
  erw [model.map_id,id_comp,Iso.hom_inv_id]

theorem post_comp (T : Ch k) (b : U ⟶ V) (c : V ⟶ W) :
    post T b ≫ post T c = post T (b ≫ c) := by
  unfold post FiberCone.rightPush
  rw [assoc,assoc,Iso.inv_hom_id_assoc,← assoc (model.map _),← CategoryTheory.Functor.map_comp,
    cov,cov,cov,((sHomFunctor (Ch k)).obj (op T)).map_comp]

theorem commute (a : A ⟶ T) (b : U ⟶ V) :
    pre U a ≫ post A b = post T b ≫ pre V a := by
  unfold pre rightRestrict post FiberCone.rightPush
  rw [assoc,assoc,Iso.inv_hom_id_assoc,← assoc (model.map _),← CategoryTheory.Functor.map_comp,
    assoc _ _ ((rightIso k V T).hom ≫ _), assoc _ _ ((rightIso k V T).hom ≫ _),
    Iso.inv_hom_id_assoc,← assoc (model.map _),← CategoryTheory.Functor.map_comp,
    cov,cov,← ConeTrack.precomposition,← ConeTrack.precomposition]
  have h := ((sHomFunctor (Ch k)).map a.op).naturality b
  erw [h]
  rfl

set_option maxRecDepth 5000 in
theorem slide_cov (b : U ⟶ V) (e : Path A T) :
    (underlyingMap (FiberCone.push k T b) ▷ I) ≫ slide V e =
      slide U e ≫ underlyingMap (FiberCone.push k A b) := by
  rw [← FiberCone.postcomposition,← FiberCone.postcomposition]
  apply NatTrans.ext
  funext s x
  have aux {n : ℕ} (a : (M A T) _⦋n⦌) (d : (M T U) _⦋n⦌) (c : (M U V) _⦋n⦌) :
      ((mappingSSetEnrichment k).comp A T V).app (op ⦋n⦌) (a,
        ((mappingSSetEnrichment k).comp T U V).app (op ⦋n⦌) (d,c)) =
      ((mappingSSetEnrichment k).comp A U V).app (op ⦋n⦌)
        (((mappingSSetEnrichment k).comp A T U).app (op ⦋n⦌) (a,d),c) := by
    rw [mappingSSetEnrichment_comp,mappingSSetEnrichment_comp,
      mappingSSetEnrichment_comp,mappingSSetEnrichment_comp,composeSimplex_assoc]
  exact aux (n:=s.unop.len) ((sHom A T).map x.2.down.op e) x.1
    ((mappingUnitEquiv k U V b).app s PUnit.unit)

private theorem time_cov {X Y : SSet.{u}} (a : X ⟶ Y) :
    (model.{u,u+1}.map a ▷ I) ≫ Right.time Y =
      Right.time X ≫ model.map (a ▷ I) := by
  apply NatTrans.ext
  funext s x
  rfl

theorem move_cov (b : U ⟶ V) (e : Path A T) :
    (post T b ▷ I) ≫ move V e = move U e ≫ post A b := by
  unfold post FiberCone.rightPush move
  rw [← assoc,← MonoidalCategory.comp_whiskerRight,assoc,assoc,Iso.inv_hom_id,comp_id,
    MonoidalCategory.comp_whiskerRight,assoc,← assoc (model.map _ ▷ I),time_cov,
    assoc,← assoc (model.map _),← CategoryTheory.Functor.map_comp,slide_cov,
    assoc,assoc,assoc,Iso.inv_hom_id_assoc,← assoc (model.map _),
    ← CategoryTheory.Functor.map_comp]

theorem post_vertex (p : T ⟶ U) (b : U ⟶ V) :
    (post T b).app _ (put 0 ((vertexHomEquiv k T U).symm p)) =
      put 0 ((vertexHomEquiv k T V).symm (p ≫ b)) := by
  have h := congrFun (NatTrans.congr_app
    (Right.toRight_natural (X:=T) (Y:=U) (X':=T) (Y':=V) (underlyingMap (FiberCone.push k T b)))
    (op ⦋0⦌)) (ULift.up ((vertexHomEquiv k T U).symm p))
  refine h.symm.trans (congrArg (put 0 (A:=T) (X:=V)) ?_)
  change ((FiberCone.push k T b).app _).hom _ = _
  apply (vertexHomEquiv k T V).injective
  rw [FiberCone.push,vertexHomEquiv_naturality,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply,id_comp]

end GLCFoundations.FilteredField.CoherentThree.Slice
