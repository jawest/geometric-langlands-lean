import GLCTerminalFace
import GLCFacePair

/-! Restrictions on actual fixed-apex spaces respect the face category. -/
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

namespace Marked
variable {a b c : Marked p} (d : Frame T p)
open SSet (stdSimplex)

abbrev simplex (a : Marked p) : Δ[a.size.val] ⟶ (Δ[p] : SSet.{u+1}) :=
  stdSimplex.map a.emb

theorem tip_eq (a : Marked p) : finalPt a.size.val ≫ simplex.{u} a = finalPt p := by
  unfold finalPt simplex
  rw [← CategoryTheory.Functor.map_comp]
  exact congrArg stdSimplex.map a.tip

abbrev face (a : Marked p) := d.subframe a.simplex a.tip_eq

def ambient (a : Marked p) : Frame.Cut d (face d a) :=
  d.liftFace a.simplex a.tip_eq

theorem route (f : a ⟶ b) :
    stdSimplex.map (inclusion f) ≫ simplex.{u} a = b.simplex := by
  unfold simplex
  rw [← CategoryTheory.Functor.map_comp,square]

def cut (f : a ⟶ b) : Frame.Cut (face d a) (face d b) where
  arrow := stdSimplex.map (inclusion f)
  front := by
    change stdSimplex.map (inclusion f) ≫ a.simplex ≫ d.base = b.simplex ≫ d.base
    rw [← assoc,route]
  tip := by
    unfold finalPt
    rw [← CategoryTheory.Functor.map_comp]
    exact congrArg stdSimplex.map (last f)

theorem via (f : a ⟶ b) (U : Ch k) :
    (ambient d a).restrict U ≫ (cut d f).restrict U = (ambient d b).restrict U :=
  Frame.Cut.raw_comp (ambient d a).front (cut d f).front (ambient d b).front (route f) U

theorem raw_identity {x : Δ[n] ⟶ N k} {i : Δ[n] ⟶ Δ[n]}
    (h : i ≫ x = x) (e : i = 𝟙 _) (U : Ch k) :
    Frame.Cut.raw i h U = 𝟙 _ := by
  subst i
  rfl

theorem identity (a : Marked p) (U : Ch k) :
    (cut d (𝟙 a)).restrict U = 𝟙 _ :=
  raw_identity (cut d (𝟙 a)).front (stdSimplex.map_id _) U

theorem compose (f : a ⟶ b) (g : b ⟶ c) (U : Ch k) :
    (cut d f).restrict U ≫ (cut d g).restrict U = (cut d (f ≫ g)).restrict U :=
  Frame.Cut.raw_comp (cut d f).front (cut d g).front (cut d (f ≫ g)).front
    (stdSimplex.map_comp (inclusion g) (inclusion f)).symm U

end Marked

end Moving
end GLCFoundations.FilteredField.CoherentThree.Slice
