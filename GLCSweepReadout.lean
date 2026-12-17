import GLCSweepContract

/-! # Mapping out of the canonical cocone at a fixed vertex

The comparison uses the existing right mapping space and signed
orientation on simplicial modules. The mixed maps are exactly
precomposition by the actual legs on the evaluated parameter.
-/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sweep
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {k : Type u} [Field k] (T X : Ch k) {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {p q l r : ℕ}
variable (c : (fiber T X) _⦋n⦌) (d : StringOf X p)
  {i i' : V.{u} p} {j j' : V.{u} n}

open PathExtension EndpointPath
abbrev send (x : (BK.whole T X) _⦋n⦌) :=
  (strictFamily T X).app (op ⦋n⦌) (ULift.up x)

theorem send_vertex (f : model X ⟶ T) :
    send T X (ordinary T X f) = cone T X f := rfl

theorem send_read (x : (BK.whole T X) _⦋n⦌) (a : (cross i j).obj t) :
    read T X (send T X x) d a =
      (sHomComp (stage X d i) (model X) T).app t
        ((mappingUnitEquiv k _ _ (Mapping.inc X (atStage X d i))).app t PUnit.unit,
          ((undo (mappingModule k (model X) T)).app t).hom ((BK.whole T X).map (time a).down.op x)) := by
  let s := atStage X d i
  let u := (Outgoing.maps T).map (Mapping.inc X s).op
  let y := (BK.whole T X).map (time a).down.op x
  unfold send
  change read T X (fromEnd T X ((BK.forward T X).app _ x)) d a = _
  rw [read_section]
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app
    (undo_map (mappingModule k (model X) T) u) t)) y
  refine h.trans ?_
  change (underlyingMap ((Outgoing.maps T).map (Mapping.inc X s).op)).app t _ = _
  rw [Outgoing.maps_restrict,← ConeTrack.precomposition]
  rfl

theorem strict_deformation :
    strictFamily T X ≫ recover T X = 𝟙 _ ∧
    endpoint _ 0 ≫ contract T X = 𝟙 _ ∧
    endpoint _ 1 ≫ contract T X = recover T X ≫ strictFamily T X ∧
    (strictFamily T X ▷ I) ≫ contract T X = hold _ ≫ strictFamily T X :=
  ⟨recover_strict T X,contract_zero T X,contract_one T X,contract_relative T X⟩

open ConeTrack
abbrev outgoing := rightMaps k T (model X)

def toCocones : outgoing T X ⟶ fiber T X :=
  fromRight k (model X) T ≫ strictFamily T X

def toMaps : fiber T X ⟶ outgoing T X :=
  recover T X ≫ intoRight k (model X) T

theorem on_image : intoRight k (model X) T ≫ toCocones T X = strictFamily T X := by
  rw [toCocones,← Category.assoc,intoRight_fromRight,Category.id_comp]

theorem mapping_out :
    endpoint _ 0 ≫ rightDeformation k (model X) T = toCocones T X ≫ toMaps T X ∧
    endpoint _ 1 ≫ rightDeformation k (model X) T = 𝟙 _ ∧
    endpoint _ 0 ≫ contract T X = 𝟙 _ ∧
    endpoint _ 1 ≫ contract T X = toMaps T X ≫ toCocones T X := by
  refine ⟨?_,rightDeformation_end k (model X) T,contract_zero T X,?_⟩
  · rw [toCocones,toMaps,Category.assoc,← Category.assoc (strictFamily T X),
      recover_strict,Category.id_comp,rightDeformation_start]
  rw [toMaps,Category.assoc,on_image,contract_one]

end GLCFoundations.FieldStages.Weights.Sweep
