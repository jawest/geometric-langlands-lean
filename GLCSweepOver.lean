import GLCSweepCorrect
/-! # Strong deformation over the Bousfield–Kan end -/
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

open PathExtension EndpointPath

def project (c : (fiber T X) _⦋n⦌) := fromEnd T X (toEnd T X c)

theorem project_map (g : ⦋m⦌ ⟶ ⦋n⦌) :
    project T X ((fiber T X).map g.op c) = (fiber T X).map g.op (project T X c) :=
  congrFun ((compare T X ≫ sectionMap T X).naturality g.op) c

def corrected (τ : Prism.Time n) :=
  affine T X (atTime T X c τ) (project T X c) (project T X (atTime T X c τ))

theorem corrected_map (τ : Prism.Time n) (g : ⦋m⦌ ⟶ ⦋n⦌) :
    corrected T X ((fiber T X).map g.op c) (g ≫ τ) = (fiber T X).map g.op (corrected T X c τ) := by
  rw [corrected,atTime_map,project_map,project_map,affine_pull]
  rfl

def over : fiber T X ⊗ I ⟶ fiber T X where
  app t p := corrected T X (n := t.unop.len) p.1 p.2.down
  naturality s t θ := by
    funext p
    exact corrected_map T X (n := s.unop.len) p.1 p.2.down (arr θ.unop)

theorem over_start (c : (fiber T X) _⦋n⦌) :
    corrected T X c (SimplexCategory.const _ _ 0) = c := by
  rw [corrected,zero,second_cancel]

theorem over_end (c : (fiber T X) _⦋n⦌) :
    corrected T X c (SimplexCategory.const _ _ 1) = fromEnd T X (toEnd T X c) := by
  rw [corrected,one,project,project,to_from,second_cancel]

theorem over_fixed (τ : Prism.Time n) (z : (BK.total T X) _⦋n⦌) :
    corrected T X (fromEnd T X z) τ = fromEnd T X z := by
  rw [corrected,fixed,second_cancel]

theorem constant (τ : Prism.Time n) :
    toEnd T X (corrected T X c τ) = toEnd T X c := by
  rw [corrected,affine_over,project,to_from]
  exact (to_from T X _).symm

theorem over_deformation :
    sectionMap T X ≫ compare T X = 𝟙 _ ∧
    endpoint _ 0 ≫ over T X = 𝟙 _ ∧
    endpoint _ 1 ≫ over T X = compare T X ≫ sectionMap T X ∧
    (sectionMap T X ▷ I) ≫ over T X = hold _ ≫ sectionMap T X ∧
    over T X ≫ compare T X = hold _ ≫ compare T X := by
  refine ⟨retraction T X,?_,?_,?_,?_⟩ <;> apply NatTrans.ext <;> funext t p
  · exact over_start T X (n := t.unop.len) p
  · exact over_end T X (n := t.unop.len) p
  · exact over_fixed T X (n := t.unop.len) p.2.down p.1.down
  exact congrArg ULift.up (constant T X (n := t.unop.len) p.1 p.2.down)

theorem canonical_fixed (τ : Prism.Time n) (θ : ⦋n⦌ ⟶ ⦋0⦌) :
    corrected (model X) X ((fiber (model X) X).map θ.op (canonical X)) τ =
      (fiber (model X) X).map θ.op (canonical X) := by
  rw [canonical,cone,resize_fromEnd,over_fixed]

namespace Detector
open FieldStages.Rational (U)
theorem over_changes (j : vectors U) :
    ∃ b, observe (corrected U U source (SimplexCategory.const _ _ 0)) j b ≠
      observe (corrected U U source (SimplexCategory.const _ _ 1)) j b := by
  rw [over_start,over_end,← one]
  exact (changed j).2.2

end Detector
end GLCFoundations.FieldStages.Weights.Sweep
