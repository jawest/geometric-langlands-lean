import GLCDoubleRectAssemble
import GLCMappingEdgeEquivalence
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.DoubleRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

open scoped FieldStages.Weights
open FiberCone.Cospan (line z)
open Square.Rational (N side side_faces)
open CochainComplex
namespace Sample

abbrev minus := -(𝟙 line)
abbrev incl := mappingCone.inr z

/-- Both nonzero arrows have a minus sign. Their composite is the
positive inclusion required by the prescribed moving face. -/
theorem exists_input (a : ℚ) :
    ∃ T : N _⦋3⦌, N.δ 0 T = triangle minus (-incl) ∧ N.δ 2 T = side a ∧
      N.δ 3 T = triangle z minus := by
  letI : SSet.Quasicategory N := mappingNerve_quasicategory ℚ
  refine fill31 _ _ _ ?_ ?_ ?_
  · refine (side_faces a).2.1.trans (Eq.trans ?_ (triangle_faces minus (-incl)).2.2.symm)
    unfold minus
    rw [Preadditive.neg_comp,Preadditive.comp_neg,neg_neg,id_comp]
  · exact (triangle_faces z minus).2.1.trans (triangle_faces minus (-incl)).1.symm
  exact (triangle_faces z minus).1.trans (side_faces a).1.symm

def input (a : ℚ) := (exists_input a).choose

theorem faces (a : ℚ) :
    N.δ 0 (input a) = triangle minus (-incl) ∧ N.δ 2 (input a) = side a ∧
      N.δ 3 (input a) = triangle z minus := (exists_input a).choose_spec

theorem no_id : minus ≠ 𝟙 line ∧ z ≠ 𝟙 line := by
  let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)
  let q (f : line ⟶ line) : ℚ := (e.inv ≫ f.f 0 ≫ e.hom).hom (1 : ℚ)
  constructor
  · intro h
    have j := congrArg q h
    dsimp only [q,minus] at j
    simp at j
    norm_num at j
  intro h
  have j := congrArg q h
  dsimp only [q,z] at j
  simp at j

theorem identity {f : line ⟶ line} {x : N _⦋0⦌}
    (e : edge f = N.σ 0 x) : f = 𝟙 line := by
  have v : vertex line = x := by
    refine Eq.trans (show vertex line = N.δ 0 (edge f) from simplicialNerveVertices.injective rfl) ?_
    rw [e]
    exact N.δ_comp_σ_self_apply 0 x
  subst x
  exact edge_injective (e.trans (edge_id line).symm)

end Sample

end GLCFoundations.DoubleRect
