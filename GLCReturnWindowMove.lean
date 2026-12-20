import GLCReturnWindowBranch
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 700000
noncomputable section
universe u
namespace GLCFoundations.ReturnWindow
open scoped Classical
open Ladder (ArrowCode tag)
open Ladder.Window (nodes src dst)
open CoherentNerve CoherentNerve.Cocones FilteredField
open CommaFinal (act)
open Cylinder (Witness)
variable {J : Type u} [SmallCategory J] {o : J} {S T : SSet.{u+1}}

open scoped FieldStages.Weights
open FieldStages.Weights
open SimplicialCategory HomologicalComplex
variable {k : Type u} [Field k] [IsFiltered J] {d : shape J ⟶ ambient k}

namespace Branch
open Mode
variable (D : Finset (Set ℕ) ⥤ Ch ℚ) (B : Ch ℚ)
def value (s : Finset (Set ℕ)) : Mode → Ch ℚ
  | bare => D.obj s
  | extra => D.obj s ⊞ B

def motion {s t : Finset (Set ℕ)} (f : s ⟶ t) :
    ∀ {x y : Mode}, (x ⟶ y) → (value D B s x ⟶ value D B t y)
  | bare,bare,_ => D.map f
  | bare,extra,_ => D.map f ≫ biprod.inl
  | extra,bare,_ => biprod.fst ≫ D.map f
  | extra,extra,a => biprod.map (D.map f) (if (a : Code extra extra).val then 𝟙 B else 0)

theorem move_id (s : Finset (Set ℕ)) (x : Mode) :
    motion D B (𝟙 s) (𝟙 x) = 𝟙 _ := by
  cases x
  · exact D.map_id _
  have e : ((𝟙 extra) : Code extra extra).val = true := if_pos rfl
  apply biprod.hom_ext <;> simp [motion,e]

theorem move_comp {s t u : Finset (Set ℕ)} (f : s ⟶ t) (g : t ⟶ u)
    {x y z : Mode} (a : x ⟶ y) (b : y ⟶ z) :
    motion D B (f ≫ g) (a ≫ b) = motion D B f a ≫ motion D B g b := by
  have no {v w : Mode} (l : v ⟶ w) (h : v ≠ extra ∨ w ≠ extra) :
      (l : Code v w).val = false := Bool.eq_false_iff.mpr (fun r =>
    h.elim (fun e => e (l.property r).1) (fun e => e (l.property r).2))
  have both : ((a ≫ b) : Code x z).val = ((a : Code x y).val && (b : Code y z).val) := rfl
  cases x <;> cases y <;> cases z
  · exact D.map_comp _ _
  · simp [motion]
  · simp [motion]
  · simp [motion]
  · simp [motion]
  · apply biprod.hom_ext <;> simp [motion,both,no a (Or.inr (by intro e;cases e))]
  · simp [motion]
  apply biprod.hom_ext <;> cases ha : (a : Code extra extra).val <;>
    cases hb : (b : Code extra extra).val <;> simp [motion,both,ha,hb]

def system : Index ⥤ Ch ℚ where
  obj x := value D B x.1 x.2
  map f := motion D B f.1 f.2
  map_id x := move_id D B x.1 x.2
  map_comp f g := move_comp D B f.1 g.1 f.2 g.2

end Branch

end GLCFoundations.ReturnWindow
