import GLCSweepCoordinates

/-! # The reverse composite in the actual join fiber -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sweep
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {k : Type u} [Field k] (T X : Ch k) {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {p q l r : ℕ}
variable (c : (fiber T X) _⦋n⦌) (d : StringOf X p)
  {i i' : V.{u} p} {j j' : V.{u} n}
open Right.Prism
variable {x y : V.{u} m}
variable (a : (cross i j) _⦋m⦌) (τ : Prism.Time n) (b : (Right.leg x) _⦋l⦌)

open PathExtension EndpointPath
theorem parts (s : Finset (vectors X)) (u v : (M T X s) _⦋m⦌)
    (h : ∀ w, (BK.part T X (op s) w).app (op ⦋m⦌) u = (BK.part T X (op s) w).app (op ⦋m⦌) v) :
    u = v := by
  have e := Outgoing.sum_glue T (coproductIsCoproduct (BK.parts X (op s))) m
    (fun w => (BK.part T X (op s) w).app (op ⦋m⦌) v)
  exact e.unique (y₁ := u) (y₂ := v) h (fun _ => rfl)

theorem value_one :
    value T X c d (SimplexCategory.const _ _ 1) a = readEnd T X (toEnd T X c) d a :=
  parts T X _ (m := m) _ _ (fun w =>
    (part_value T X c d a w).trans (part_end T X c d a w).symm)

theorem one : atTime T X c (SimplexCategory.const _ _ 1) = fromEnd T X (toEnd T X c) := by
  apply Sweep.ext
  intro p d i j t a
  rw [read_time,read_section]
  exact value_one T X c d (m := t.unop.len) a

theorem finish : endpoint (fiber T X) 1 ≫ cylinder T X = compare T X ≫ sectionMap T X := by
  apply NatTrans.ext
  funext t w
  exact one T X (n := t.unop.len) w

theorem deformation :
    sectionMap T X ≫ compare T X = 𝟙 _ ∧
    endpoint (fiber T X) 0 ≫ cylinder T X = 𝟙 _ ∧
    endpoint (fiber T X) 1 ≫ cylinder T X = compare T X ≫ sectionMap T X ∧
    (sectionMap T X ▷ I) ≫ cylinder T X = hold _ ≫ sectionMap T X :=
  ⟨retraction T X,start T X,finish T X,relative T X⟩

end GLCFoundations.FieldStages.Weights.Sweep
