import GLCRelativeStageCone
import GLCFilteredNormalized

/-! Non-monic control on distinct stages. The same boundary holds
before passage to a later stage. The interior equality does not. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits MonoidalCategory
open Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.RelativeStage
open scoped Classical
variable {J : Type u} [SmallCategory J] {F : J ⥤ SSet.{u}} {z : Cocone F}
  {K L X Y Z : SSet.{u}} {i : J}

namespace Rational
open FieldStages.Weights FieldStages.Weights.Telescope.Idem
open SignedSpan.Rational (line)
open FieldStages.Rational (U)
open FieldStages.Mapping.Rational (unitEdge finite_line positive)
open AlgebraicTopology AlexanderWhitney
open PathExtension SimplicialModule SimplicialCategory TruncatedHom ConnectiveFiber
open scoped FieldStages.Weights

abbrev T : Ch ℚ := FieldStages.model U
abbrev D : ℕ ⥤ Ch ℚ := index ⋙ action (0 : T ⟶ T) (by rw [zero_comp])
abbrev u : 0 ⟶ (1 : ℕ) := homOfLE (by decide)
abbrev R := (maps line) ⋙ forgetToSSet ℚ
abbrev M := mappingModule ℚ line T
abbrev E := D ⋙ R
abbrev edge : (Δ[1] : SSet) ⟶ E.obj 0 := SSet.yonedaEquiv.symm unitEdge
abbrev trivialEdge : (Δ[1] : SSet) ⟶ E.obj 0 := zeroOn M _
abbrev face : (Δ[0] : SSet) ⟶ Δ[1] := SSet.stdSimplex.map (SimplexCategory.δ 1)

theorem zero_transition : D.map u = 0 := rfl

theorem differing : edge ≠ trivialEdge := by
  intro w
  apply FieldStages.Weights.FiniteSupport.Rational.unit_nonzero
  have a := congrArg SSet.yonedaEquiv w
  rw [edge,Equiv.apply_symm_apply] at a
  exact a

theorem same_boundary : face ≫ edge = face ≫ trivialEdge := by
  apply SSet.yonedaEquiv.injective
  have e : (M.δ 1).hom unitEdge = 0 := by
    have h : includeN M 1 ≫ M.δ 1 = 0 :=
      DoldKan.HigherFacesVanish.inclusionOfMooreComplexMap (X := M)
        0 0 (by decide)
    rw [unitEdge,cochainEdge,← LinearMap.comp_apply,← ModuleCat.hom_comp,h]
    rfl
  have p := congrFun (edge.naturality (SimplexCategory.δ 1).op) (SSet.yonedaEquiv (𝟙 _))
  refine p.trans ?_
  change (M.δ 1).hom (SSet.yonedaEquiv edge) = 0
  rw [edge,Equiv.apply_symm_apply,e]

theorem dies : edge ≫ E.map u = trivialEdge ≫ E.map u := by
  have a (x : (Δ[1] : SSet) ⟶ E.obj 0) : x ≫ E.map u = zeroOn M _ := by
    change x ≫ R.map (D.map u) = _
    rw [zero_transition]
    apply NatTrans.ext
    funext i v
    exact SignedCospan.res_zero ℚ line i (x.app i v)
  exact (a _).trans (a _).symm

theorem nonmono : ¬ Mono (D.map u) := by
  intro h
  have w : 𝟙 (D.obj 0) = 0 := (cancel_mono (D.map u)).mp (by rw [id_comp,zero_comp,zero_transition])
  have m : E.map u = 𝟙 (E.obj 0) := by
    change R.map (D.map u) = 𝟙 (R.obj T)
    rw [zero_transition]
    exact (congrArg (fun f : T ⟶ T => R.map f) w.symm).trans (R.map_id _)
  apply differing
  have r := dies
  rw [m,comp_id,comp_id] at r
  exact r
end Rational

end GLCFoundations.FilteredField.RelativeStage
