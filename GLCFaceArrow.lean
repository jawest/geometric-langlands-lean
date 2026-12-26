import GLCFaceInitial
import Mathlib.CategoryTheory.Types

/-! The exact condition for naturality of a transition factored through the observations. -/
open CategoryTheory CategoryTheory.Category
set_option warningAsError true
universe u v
namespace GLCFoundations.FilteredField.FaceSections
variable {C : Type u} [Category.{v} C] {X X' Y Y' P Q : C}

theorem transition_iff (r : X ⟶ P) (r' : X' ⟶ P) (s : P ⟶ X) (hs : s ≫ r = 𝟙 P)
    (a : X ⟶ X') (b : Y ⟶ Y') (ha : a ≫ r' = r)
    (f : P ⟶ Q) (t : Q ⟶ Y) (t' : Q ⟶ Y') :
    (r ≫ f ≫ t) ≫ b = a ≫ r' ≫ f ≫ t' ↔ f ≫ t ≫ b = f ≫ t' := by
  rw [← assoc a,ha,assoc,assoc]
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  have k := congrArg (fun m : X ⟶ Y' => s ≫ m) h
  dsimp only at k
  rwa [← assoc,← assoc s r,hs,id_comp,id_comp] at k

namespace Control
def forgetBit : (Bool × Bool : Type) ⟶ (Bool : Type) := Prod.fst
def zeroBit : (Bool : Type) ⟶ (Bool × Bool : Type) := fun b => (b,false)
def echo : (Bool : Type) ⟶ (Bool × Bool : Type) := fun b => (b,b)
def drop : (Bool : Type) ⟶ (Bool : Type) := fun _ => false

theorem bad :
    zeroBit ≫ forgetBit = 𝟙 _ ∧ echo ≫ forgetBit = 𝟙 _ ∧
    (forgetBit ≫ 𝟙 _ ≫ zeroBit) ≫ 𝟙 _ ≠ 𝟙 _ ≫ forgetBit ≫ 𝟙 _ ≫ echo ∧
    (forgetBit ≫ drop ≫ zeroBit) ≫ 𝟙 _ = 𝟙 _ ≫ forgetBit ≫ drop ≫ echo := by
  refine ⟨rfl,rfl,?_,rfl⟩
  intro h
  have k : (true,false) = (true,true) := congrFun h (true,false)
  cases k
end Control
end GLCFoundations.FilteredField.FaceSections
