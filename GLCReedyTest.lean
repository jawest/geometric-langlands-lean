import GLCReedyDelay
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
open HomComplex SimplicialCategory MonoidalCategory PathExtension
open Mapping (Space)

theorem strict_path (i) : move (out f (i+1)) (slide f i) = actualTrack f i := by
  apply ConeTrack.edge_ext
  · rw [move_start,out_step,node_out]
    have h := Ordinal.path_start f (Nat.le_succ i)
    rw [Ordinal.path_adjacent,mappingSimplicialCategory_vertex k] at h
    exact h.symm
  rw [move_read,cell_out,cylinder,mappingCone.map,mappingCone.inl_desc]
  exact (normalized f i).symm

theorem evaluate_strict (A : Ch k) (i) :
    track f A i ≫ underlyingMap (evaluate f A) = film A (actualTrack f i) := by
  change film A (slide f i) ≫ underlyingMap (enter f A (i+1) ≫ evaluate f A) = _
  rw [enter_evaluate,film_post,strict_path]

theorem moving (i : ℕ) :
    Test.coeff i (move (out Test.maps (i+1)) (slide Test.maps i)) = -1 ∧
      ¬ ∃ x, (sHom (Test.lines i) (telescope Test.maps)).σ (0 : Fin 1) x = move (out Test.maps (i+1)) (slide Test.maps i) := by
  rw [strict_path]
  exact ⟨Test.trace i,Test.moving i⟩

open Example (source addLine line_good nonzero)
def positive (i : ℕ) : hom 1 (regular addLine source) :=
  (effect 1 (leg addLine source (i+1))).hom (Example.next i)

theorem survives (i : ℕ) : (effect 1 (evaluate addLine source)).hom (positive i) = Example.witness i := by
  change (effect 1 (leg addLine source (i+1)) ≫ effect 1 (evaluate addLine source)).hom _ = _
  rw [effect_comp,evaluate_leg]
  rfl

theorem projects (i : ℕ) : (effect 1 (erase addLine source)).hom (positive i) = Example.image i := by
  change (effect 1 (leg addLine source (i+1)) ≫ effect 1 (erase addLine source)).hom _ = _
  rw [effect_comp,erase_leg]
  rfl

theorem regression (i : ℕ) :
    BasedEquiv (evaluate addLine source) ∧ positive i ≠ 0 ∧
      (effect 1 (erase addLine source)).hom (positive i) = Example.image i ∧
      (effect 1 (evaluate addLine source)).hom (positive i) = Example.witness i ∧
      (∀ x, (push 1 source (legMap addLine i)).hom x ≠ Example.witness i) ∧
      Test.coeff i (move (out Test.maps (i+1)) (slide Test.maps i)) = -1 := by
  refine ⟨evaluate_equiv _ (line_good 0),?_,projects i,survives i,Example.outside i,(moving i).1⟩
  intro e
  apply nonzero i
  rw [← survives,e,map_zero]

end GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
