import GLCLinearPostSigned
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.LinearPost
open scoped Classical Spaces TensorProduct
open SimplicialModule (underlying)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}

open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable (A B D E : Ch k)
open CoherentNerve

/-- A simplicial retraction evaluated at the identity in every degree. -/
def unitEval : hom (M A A) (M A D) ⟶ underlying (M A D) :=
  (λ_ _).inv ≫ (eId SSet A ▷ _) ≫ evaluate (M A A) (M A D)

theorem section_eq : act A A D ≫ unitEval A D = 𝟙 _ := by
  apply NatTrans.ext
  funext t g
  exact recovers A D g

namespace Signed
open Square.Rational (C side)
open FiberCone.Cospan (line)
open CochainComplex.HomComplex

theorem moving {a : ℚ} (ha : a ≠ 0) :
    ¬ ∃ x, (hom (M line line) (M line C)).σ 0 x = track a := by
  rintro ⟨x,h⟩
  let f := unitEval line C
  have q : ((M line C).σ 0).hom (f.app (op ⦋0⦌) x) = extracted a := by
    change (underlying (M line C)).σ 0 (f.app (op ⦋0⦌) x) = f.app (op ⦋1⦌) (track a)
    rw [← h]
    exact (congrFun (f.naturality (SimplexCategory.σ (0 : Fin 1)).op) x).symm
  apply ha
  rw [← trace a]
  unfold coefficient
  dsimp only
  rw [← q,simplexRead_degenerate,Cochain.zero_v,zero_comp,comp_zero]
  rfl

theorem track_injective : Function.Injective track := by
  intro a b h
  have j : extracted a = extracted b := by unfold extracted; rw [h]
  rw [← trace a,← trace b]
  unfold coefficient
  rw [j]

theorem mapped_injective : Function.Injective mapped := by
  intro a b e
  have h : cell a = cell b := congrArg Cocones.read e
  rw [cell_eq,cell_eq] at h
  have aux {x y : (nerve ℚ) _⦋2⦌} (l : x = y) :
      HEq (trianglePath x) (trianglePath y) := by subst y; rfl
  exact track_injective (eq_of_heq (aux h))

/-- Two lifts of one coherent arrow diagram, with the same tip and
all three ordinary edges fixed. The linear tracks recover opposite signs. -/
theorem regression :
    (mapped 1).tip = (mapped (-1)).tip ∧
    (∀ i, (nerve ℚ).δ i (cell 1) = (nerve ℚ).δ i (cell (-1))) ∧
    mapped 1 ≠ mapped (-1) ∧ coefficient 1 = 1 ∧ coefficient (-1) = -1 ∧
    ¬ ∃ x, (hom (M line line) (M line C)).σ 0 x = track 1 :=
  ⟨same_tip _ _,boundary _ _,fun h => (by norm_num : (1 : ℚ) ≠ -1) (mapped_injective h),
    trace _,trace _,moving one_ne_zero⟩

end Signed

end GLCFoundations.LinearPost
