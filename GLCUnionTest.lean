import GLCUnionApex
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly.Union.Tower
open scoped Classical
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {S K X Y : SSet.{u}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

open scoped FieldStages.Weights
open FieldStages.Weights (ambient Ch)
open FieldStages.Weights.Telescope (naturals inclusion extended sequence telescope)
open SimplicialCategory
variable {k : Type u} [Field k] {L : SSet.{u+1}} {R : Tower L} {g : L ⟶ ambient k}

/-- Every small indexing simplicial set, lifted to the nerve universe. -/
theorem lifted_colimit (d : SSet.uliftFunctor.{u+1}.obj K ⟶ ambient k) : HasColimit d := by
  apply small_colimit d
  intro i
  let f : (SSet.uliftFunctor.{u+1}.obj K).nonDegenerate i → K _⦋i⦌ := fun x => x.val.down
  exact small_of_injective (f := f) fun _ _ e => Subtype.ext (ULift.ext _ _ e)

namespace Example
open FieldStages.Weights.Telescope.Coherent (firstThree first_value front_three)
open FieldStages.Weights.Telescope.Coherent.Example (flat agreement moving)
abbrev actual := FieldStages.Weights.Telescope.Coherent.Example.diagram
open Square.Rational (side)
abbrev stages := skeleta naturals.{1}

def word (n : ℕ) : naturals.{1} _⦋n⦌ :=
  ULift.up (show ComposableArrows ℕ n from {
    obj := Fin.val
    map h := homOfLE (leOfHom h)
    map_id _ := Subsingleton.elim _ _
    map_comp _ _ := Subsingleton.elim _ _ })

/-- Each stage misses a strictly increasing word added at the next stage. -/
theorem fresh (n : ℕ) : word n ∉ (stages.dom n).obj _ ∧
    word n ∈ (stages.dom (n+1)).obj _ := by
  refine ⟨?_,Layer.through _ _ (Nat.lt_succ_self n) _⟩
  rintro ⟨m,h,f,y,e⟩
  have at_pos (i) : y.down.obj (f.toOrderHom i) = i.val :=
    congrArg (fun w : naturals.{1} _⦋n⦌ => w.down.obj i) e
  have inj : Function.Injective f.toOrderHom := by
    intro i j l
    exact Fin.ext ((at_pos i).symm.trans ((congrArg y.down.obj l).trans (at_pos j)))
  have c := Fintype.card_le_of_injective _ inj
  change Fintype.card (Fin (n+1)) ≤ Fintype.card (Fin (m+1)) at c
  rw [Fintype.card_fin,Fintype.card_fin] at c
  omega

theorem on_vertices (x : naturals.{1} _⦋0⦌) : actual.app _ x = flat.app _ x := by
  have h : naturals.δ 0 (naturals.σ 0 x) = x := SSet.δ_comp_σ_self_apply (0 : Fin 1) x
  exact (congrArg (actual.app _) h.symm).trans
    ((congrFun (actual.naturality (SimplexCategory.δ (0 : Fin 2)).op) _).trans
      ((congrArg ((ambient ℚ).δ (0 : Fin 2)) (agreement (naturals.σ 0 x))).trans
        ((congrFun (flat.naturality (SimplexCategory.δ (0 : Fin 2)).op) _).symm.trans
          (congrArg (flat.app _) h))))

theorem before : stages.part actual 2 = stages.part flat 2 := by
  apply NatTrans.ext
  funext t x
  obtain ⟨a,⟨m,h,f,y,rfl⟩⟩ := x
  refine (congrFun (actual.naturality f.op) y).trans ?_
  refine Eq.trans ?_ (congrFun (flat.naturality f.op) y).symm
  apply congrArg ((ambient ℚ).map f.op)
  have w : m = 0 ∨ m = 1 := by omega
  rcases w with rfl|rfl
  · exact on_vertices y
  exact agreement y

abbrev triangle : (stages.dom 3 : SSet) _⦋2⦌ := ⟨firstThree,(fresh 2).2⟩

open FiberCone.Cospan (z) in
open CochainComplex in
theorem after : stages.part actual 3 ≠ stages.part flat 3 := by
  intro e
  have h : actual.app _ firstThree = flat.app _ firstThree :=
    congrFun (NatTrans.congr_app e _) triangle
  exact FieldStages.Weights.Telescope.Coherent.Example.no_strict
      (ComposableArrows.mk₂ z (mappingCone.inr z))
      ((first_value (side 1)).symm.trans (h.trans (first_value _)))

theorem crossing (x : ConeData actual 0) :
    (ambient ℚ).δ (3 : Fin 4) (((stages.read actual).app (op ⦋0⦌) x).atStage 3 |>.cells.app _ triangle) =
      side 1 := by
  change (ambient ℚ).map (SimplexCategory.δ (3 : Fin 4)).op _ = _
  rw [front_three]
  exact (congrFun (NatTrans.congr_app x.base (op ⦋2⦌)) firstThree).trans (first_value _)

theorem regression :
    (∀ n, word n ∉ (stages.dom n).obj _) ∧ stages.part actual 2 = stages.part flat 2 ∧
    (¬ ∃ a, trianglePath (C := Ch ℚ) (side 1) = (sHom _ _).σ 0 a) ∧
    ∃ x, IsColimitVertex actual x ∧
      (ambient ℚ).δ (3 : Fin 4) (((stages.read actual).app (op ⦋0⦌) x).atStage 3 |>.cells.app _ triangle) =
        side 1 := by
  obtain ⟨x,hx⟩ := lifted_colimit (K := nerve ℕ) actual
  exact ⟨fun n => (fresh n).1,before,moving,x,hx,crossing x⟩
end Example

end GLCFoundations.CoherentNerve.Cocones.Assembly.Union.Tower
