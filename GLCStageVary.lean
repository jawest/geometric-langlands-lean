import GLCTrackInspect
import GLCTrackAnchor
import GLCTrackPost

/-! The whole incoming simplex may vary while its final vertex stays marked. -/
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
variable {U V W Q : Ch k} {w : Track f g l}


namespace Moving
variable {p n : ℕ}

structure Frame (T : Ch k) (p : ℕ) where
  base : Δ[p] ⟶ N k
  last : SSet.yonedaEquiv (finalPt p ≫ base) = Right.point T

namespace Frame
variable (d : Frame T p) (U : Ch k)

abbrev space := reverse (fixedAt d.base (Right.point U))

def frameIso : reverse (fixedAt (finalPt p ≫ d.base) (Right.point U)) ≅ R T U :=
  singletonIso _ _ ≪≫
    (Reflection.mapsIso (Reflection.nerveIso (Ch k)) (Reflection.opposite_point U)
      (by rw [d.last]; exact Reflection.opposite_point T) :
        Cylinder.Inc (SSet.yonedaEquiv (finalPt p ≫ d.base)) (Right.point U) ≅
          Right.hom (op U) (op T)) ≪≫
    Right.flagsIso (op U) (op T) ≪≫ (rightIso k U T).symm

def observe : d.space U ⟶ R T U :=
  Cones.revMap (trim d.base (Right.point U)) ≫ (d.frameIso U).hom

theorem cover : Covers (d.observe U) := by
  letI : SSet.Quasicategory (N k) := mappingNerve_quasicategory k
  exact iso_covers _ (reverse_covers (trim_covers d.base (Right.point U))) (d.frameIso U)

theorem split : ∃ s : R T U ⟶ d.space U, s ≫ d.observe U = 𝟙 _ := by
  obtain ⟨s,e,_⟩ := prescribe (d.cover U) (fun i : Empty => i.elim) (fun i => i.elim)
  exact ⟨s,e⟩

def extend := (d.split U).choose

theorem section_eq : d.extend U ≫ d.observe U = 𝟙 _ := (d.split U).choose_spec

theorem front_eq (x : d.space U _⦋n⦌) :
    (N k).map (front p n).op (Cocones.read x.val) = SSet.yonedaEquiv d.base :=
  read_base x.val

theorem back_eq (x : d.space U _⦋n⦌) :
    (N k).map (back p n).op (Cocones.read x.val) =
      (N k).map (SimplexCategory.const _ _ 0).op (Right.point U) :=
  (read_tip x.val).trans x.property

end Frame

def probes (T : Ch k) : Ch k ⥤ SSet.{u+1} where
  obj X := R T X
  map b := post T b
  map_id := post_id T
  map_comp b c := (post_comp T b c).symm

end Moving
end GLCFoundations.FilteredField.CoherentThree.Slice
