import GLCFaceTrim

/-! The two faces 013 and 023 meet on 03. Restrict one section from the entire tetrahedron. -/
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

namespace Frame
open SSet (stdSimplex)

def subframe (x : Frame T p) (a : Δ[n] ⟶ Δ[p]) (h : finalPt n ≫ a = finalPt p) :
    Frame T n where
  base := a ≫ x.base
  last := by rw [← assoc,h,x.last]

def liftFace (x : Frame T p) (a : Δ[n] ⟶ Δ[p]) (h : finalPt n ≫ a = finalPt p) :
    Cut x (x.subframe a h) := ⟨a,rfl,h⟩

namespace Pair
variable (d : Frame T 3)
abbrev δ₂ : Δ[2] ⟶ (Δ[3] : SSet.{u+1}) := stdSimplex.map (SimplexCategory.δ 2)
abbrev δ₁ : Δ[2] ⟶ (Δ[3] : SSet.{u+1}) := stdSimplex.map (SimplexCategory.δ 1)
abbrev edge03 : Δ[1] ⟶ (Δ[2] : SSet.{u+1}) := stdSimplex.map (SimplexCategory.δ 1)

theorem last₂ : finalPt 2 ≫ δ₂.{u} = finalPt 3 := by
  unfold finalPt δ₂
  rw [← CategoryTheory.Functor.map_comp]
  rfl

theorem last₁ : finalPt 2 ≫ δ₁.{u} = finalPt 3 := by
  unfold finalPt δ₁
  rw [← CategoryTheory.Functor.map_comp]
  rfl

theorem last03 : finalPt 1 ≫ edge03.{u} = finalPt 2 := by
  unfold finalPt edge03
  rw [← CategoryTheory.Functor.map_comp]
  rfl

theorem meet : edge03.{u} ≫ δ₂ = edge03 ≫ δ₁ := by
  unfold edge03 δ₂ δ₁
  rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp]
  exact congrArg stdSimplex.map (SimplexCategory.δ_comp_δ_self (i:=(1 : Fin 3))).symm

abbrev left := d.subframe δ₂ last₂
abbrev right := d.subframe δ₁ last₁
abbrev common := (left d).subframe edge03 last03
abbrev leftCut : Cut d (left d) := d.liftFace δ₂ last₂
abbrev rightCut : Cut d (right d) := d.liftFace δ₁ last₁
abbrev LC : Cut (left d) (common d) := (left d).liftFace edge03 last03
def RC : Cut (right d) (common d) where
  arrow := edge03
  front := by
    change edge03 ≫ δ₁ ≫ d.base = edge03 ≫ δ₂ ≫ d.base
    rw [← assoc,← assoc,meet]
  tip := last03

theorem commute (U : Ch k) :
    (leftCut d).restrict U ≫ (LC d).restrict U = (rightCut d).restrict U ≫ (RC d).restrict U :=
  Cut.intersection _ _ _ _ meet U

theorem compatible (U : Ch k) :
    (d.extend U ≫ (leftCut d).restrict U) ≫ (LC d).restrict U =
      (d.extend U ≫ (rightCut d).restrict U) ≫ (RC d).restrict U :=
  FaceSections.intersection _ _ _ _ (commute d U) _

end Pair
end Frame

end Moving
end GLCFoundations.FilteredField.CoherentThree.Slice
