import GLCOutgoingCells

/-! # Split restrictions and Kan lifting -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v w
namespace GLCFoundations.FieldStages
open scoped Classical
open HomologicalComplex
variable {k : Type u} [Field k]
local notation "M" => Mod k
variable (T : CochainComplex (ModuleCat.{u} k) ℤ)
open Simplicial Opposite CochainComplex.HomComplex TruncatedHom ConnectiveFiber
namespace Outgoing
variable {A B : CochainComplex (ModuleCat.{u} k) ℤ}
variable (X : CochainComplex (ModuleCat.{u} k) ℤ)
open MappingFiber FiberCone

open SimplicialModule
open scoped SSet.modelCategoryQuillen

theorem split_restrict (f : A ⟶ B) (g : B ⟶ A) (h : f ≫ g = 𝟙 _) :
    restrict k T g ≫ restrict k T f = 𝟙 _ := by
  rw [restrict_comp,h,Mapping.restrict_id]

theorem moore_surjective {V W : SimplicialObject M} (p : V ⟶ W) (s : W ⟶ V)
    (h : s ≫ p = 𝟙 _) (n : ℕ) : Function.Surjective ((Abelian.DoldKan.N.map p).f n).hom := by
  intro x
  refine ⟨((Abelian.DoldKan.N.map s).f n).hom x,?_⟩
  have t : Abelian.DoldKan.N.map s ≫ Abelian.DoldKan.N.map p = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp,h,CategoryTheory.Functor.map_id]
  exact congrArg (fun m => ModuleCat.Hom.hom (HomologicalComplex.Hom.f m n) x) t

theorem restriction_fibration (f : A ⟶ B) (g : B ⟶ A) (h : f ≫ g = 𝟙 _) :
    HomotopicalAlgebra.Fibration (underlyingMap (restrict k T f)) :=
  fibration_of_moore_surjective _ (fun n =>
    moore_surjective _ _ (split_restrict T f g h) (n+1))

theorem stage_split (s : Finset (vectors X)) :
    restrict k T (Mapping.cut X s) ≫ restrict k T (Mapping.inc X s) = 𝟙 _ :=
  split_restrict T _ _ (split _ (fieldBasisCofanIsColimit (basis X)) _)

theorem stage_fibration (s : Finset (vectors X)) :
    HomotopicalAlgebra.Fibration (underlyingMap (restrict k T (Mapping.inc X s))) :=
  restriction_fibration T _ (Mapping.cut X s) (split _ (fieldBasisCofanIsColimit (basis X)) _)

variable {s t : Finset (vectors X)}

abbrev sectionMap (_f : s ⟶ t) :
    mappingModule k ((stages X).obj s) T ⟶ mappingModule k ((stages X).obj t) T :=
  restrict k T (Mapping.inc X t ≫ Mapping.cut X s)

theorem transition_split (f : s ⟶ t) :
    sectionMap T X f ≫ restrict k T ((stages X).map f) = 𝟙 _ := by
  apply split_restrict
  rw [← assoc,show (stages X).map f ≫ Mapping.inc X t = Mapping.inc X s from (splitCocone X).w f]
  exact split _ (fieldBasisCofanIsColimit (basis X)) _

theorem transition_fibration (f : s ⟶ t) :
    HomotopicalAlgebra.Fibration (underlyingMap (restrict k T ((stages X).map f))) :=
  fibration_of_moore_surjective _ (fun n =>
    moore_surjective _ _ (transition_split T X f) (n+1))

theorem transition_horn (f : s ⟶ t) {n : ℕ} (r : Fin (n+2))
    (a : (Λ[n+1,r] : SSet) ⟶ Mapping.Space ((stages X).obj t) T)
    (b : Δ[n+1] ⟶ Mapping.Space ((stages X).obj s) T)
    (sq : CommSq a Λ[n+1,r].ι (underlyingMap (restrict k T ((stages X).map f))) b) :
    ∃ l : Δ[n+1] ⟶ Mapping.Space ((stages X).obj t) T,
      Λ[n+1,r].ι ≫ l = a ∧ l ≫ underlyingMap (restrict k T ((stages X).map f)) = b :=
  horn_lift _ (moore_surjective _ _ (transition_split T X f) (n+1)) r a b sq

end Outgoing
end GLCFoundations.FieldStages
