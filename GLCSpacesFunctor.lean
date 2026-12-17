import GLCSpacesNerve
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces
open CoherentNerve.Span (turn reverse turn_turn turn_comp clock)
open CoherentNerve.Right (arr)
open Cylinder (revTime revTime_map revTime_clock)
open EndpointPath (I)
open scoped Classical
variable {X Y Z : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}

variable {C : Type (u+1)} [Category.{u} C] [SimplicialCategory C]
variable (A B D E : C)

def action : sHom B D ⟶ maps (sHom A B) (sHom A D) :=
  MonoidalClosed.curry (sHomComp A B D)

theorem evaluate (x : (sHom A B).obj t) (f : (sHom B D).obj t) :
    (eval _ _).app t (x,(action A B D).app t f) = (sHomComp A B D).app t (x,f) := by
  have e := MonoidalClosed.uncurry_curry (sHomComp A B D)
  rw [MonoidalClosed.uncurry_eq] at e
  exact congrFun (NatTrans.congr_app e t) (x,f)

theorem action_id : eId SSet B ≫ action A B B = MonoidalClosed.id (sHom A B) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left,action,MonoidalClosed.uncurry_curry,
    MonoidalClosed.id_eq,MonoidalClosed.uncurry_curry]
  apply NatTrans.ext
  funext t x
  exact congrFun (NatTrans.congr_app (e_comp_id SSet A B) t) x.1

theorem action_comp : sHomComp B D E ≫ action A B E =
    (action A B D ⊗ action A D E) ≫ MonoidalClosed.comp _ _ _ := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left,MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_eq,MonoidalClosed.uncurry_eq]
  apply NatTrans.ext
  funext t x
  let a := x.1
  let b := x.2.1
  let d := x.2.2
  change (eval _ _).app t (a,(action A B E).app t ((sHomComp B D E).app t (b,d))) =
    (eval _ _).app t (a,(MonoidalClosed.comp (sHom A B) (sHom A D) (sHom A E)).app t
      ((action A B D).app t b,(action A D E).app t d))
  rw [evaluate,eval_comp,evaluate,evaluate]
  exact (congrFun (NatTrans.congr_app (e_assoc SSet A B D E) t) x).symm

variable (h : ∀ B : C, SSet.KanComplex (sHom A B))

/-- The enriched covariant representable at A, with values in spaces. -/
def represent : EnrichedFunctor SSet C Kan.{u} where
  obj B := ⟨sHom A B,h B⟩
  map := action A
  map_id := action_id A
  map_comp := action_comp A

def representNerve : SimplicialNerve C ⟶ nerve.{u} := onNerve (represent A h)

/-- Evaluation at the identity recovers every simplex. -/
def atId : maps (sHom A A) (sHom A B) ⟶ sHom A B :=
  (λ_ _).inv ≫ (eId SSet A ▷ _) ≫ eval _ _

theorem action_atId : action A A B ≫ atId A B = 𝟙 _ := by
  apply NatTrans.ext
  funext t x
  exact (evaluate A A B ((eId SSet A).app t PUnit.unit) x).trans
    (congrFun (NatTrans.congr_app (e_id_comp SSet A B) t) x)

end GLCFoundations.Spaces
