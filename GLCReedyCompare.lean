import GLCReedyMono
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
open CoherentNerve CochainComplex HomologicalComplex SimplicialModule
open scoped Classical ZeroObject
variable {k : Type u} [Field k] {F : ℕ → Ch k} (f : ∀ i, F i ⟶ F (i+1))
variable {A B C : Ch k} {i j : ℕ}
local notation "Q" => HomotopyCategory.quotient (Mod k) (ComplexShape.up ℤ)

variable (n : ℕ)
theorem iso_proj (A : Ch k) (i) : IsIso (push n A (proj F i)) := by
  refine ⟨push n A (node F i),?_,?_⟩
  · rw [push_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (encode n A _).injective
    rw [encode_push,proj_node,comp_id]
    rfl
  rw [push_comp,show node F i ≫ proj F i = 𝟙 _ from biprod.inr_snd,push_id]

def projectionIso (A : Ch k) : stages (transition f) n A ≅ stages f n A := by
  let m := whiskerRight (projection f) (homology n A)
  have h : IsIso m := by
    letI : ∀ i, IsIso (m.app i) := fun i => iso_proj (F := F) n A i
    exact NatIso.isIso_of_isIso_app m
  exact asIso m

theorem effect_comp {X Y Z : SimplicialObject (Mod k)} (b : X ⟶ Y) (c : Y ⟶ Z) :
    effect n b ≫ effect n c = effect n (b ≫ c) := by
  rw [effect,effect,effect,← homologyMap_comp,← Functor.map_comp]

theorem normalized_erase (A : Ch k) : IsIso (effect n (erase f A)) := by
  let g := projectionIso f n A
  let c := (Limits.Cocones.precompose g.hom).obj (sourceCone f n A)
  let h : IsColimit c := (IsColimit.precomposeHomEquiv g _).symm (sourceColimit f n A)
  have e : effect n (erase f A) =
      ((sourceColimit (transition f) n A).coconePointUniqueUpToIso h).hom := by
    apply (sourceColimit (transition f) n A).hom_ext
    intro i
    rw [IsColimit.comp_coconePointUniqueUpToIso_hom]
    change effect n (enter f A i) ≫ _ =
      effect n ((maps A).map (proj F i)) ≫ effect n (colimit.ι (spaces f A) i)
    rw [effect_comp,effect_comp,enter_erase]
  rw [e]
  infer_instance

theorem normalized_evaluate (a : PerfectNerve.Good A) :
    effect n (evaluate f A) = effect n (erase f A) ≫ (afterColimit f n a).hom := by
  apply (sourceColimit (transition f) n A).hom_ext
  intro i
  change effect n (enter f A i) ≫ _ = effect n (enter f A i) ≫ _ ≫ _
  rw [← assoc,effect_comp,effect_comp,enter_evaluate,enter_erase,← effect_comp,
    assoc,after_leg]
  change push n A (out f i) = push n A (proj F i) ≫ push n A (legMap f i)
  rw [push_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (encode n A _).injective
  rw [encode_push,encode_push,out_quotient,Functor.map_comp _ (proj F i)]

theorem iso_evaluate (a : PerfectNerve.Good A) : IsIso (effect n (evaluate f A)) := by
  rw [normalized_evaluate f n a]
  have h := normalized_erase f n A
  infer_instance

end GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
