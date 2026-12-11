import GLCMappingComplex
import Mathlib.Algebra.Homology.Single

/-!
# A mapping complex sees a class outside degree zero

For the same nonzero object in degrees zero and minus one, the mapping
complex has a degree-minus-one cycle that is not a boundary. This uses
actual complexes, but it does not identify their derived Hom.
-/

open CategoryTheory Limits
open CochainComplex.HomComplex
set_option warningAsError true

namespace GLCFoundations

variable {A : Type*} [Category A] [Preadditive A] [HasZeroObject A]
variable (X : A)

noncomputable abbrev singleAt (i : ℤ) : CochainComplex A ℤ :=
  (HomologicalComplex.single A (ComplexShape.up ℤ) i).obj X

theorem offDegree_eq_zero {n : ℤ} (hn : n ≠ -1)
    (z : Cochain (singleAt X 0) (singleAt X (-1)) n) : z = 0 := by
  apply Cochain.ext
  intro p q hpq
  rw [Cochain.zero_v]
  by_cases hp : p = 0
  · have hq : q ≠ -1 := by omega
    exact (HomologicalComplex.isZero_single_obj_X _ (-1) X q hq).eq_of_tgt _ _
  · exact (HomologicalComplex.isZero_single_obj_X _ 0 X p hp).eq_of_src _ _

noncomputable def witness : Cochain (singleAt X 0) (singleAt X (-1)) (-1) :=
  Cochain.mk fun p q _ =>
    if hp : p = 0 then
      if hq : q = -1 then
        (HomologicalComplex.singleObjXIsoOfEq _ 0 X p hp).hom ≫
          (HomologicalComplex.singleObjXIsoOfEq _ (-1) X q hq).inv
      else 0
    else 0

theorem witness_not_zero (hX : 𝟙 X ≠ 0) : witness X ≠ 0 := by
  intro e
  have h := Cochain.congr_v e 0 (-1) (by omega)
  simp only [witness, Cochain.mk_v, dite_true, Cochain.zero_v] at h
  exact hX (by
    calc
      𝟙 X = (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 X 0 rfl).inv ≫
          ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 X 0 rfl).hom ≫
            (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) (-1) X (-1) rfl).inv) ≫
          (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) (-1) X (-1) rfl).hom := by simp
      _ = 0 := by rw [h]; simp)

theorem witness_cycle_not_boundary (hX : 𝟙 X ≠ 0) :
    δ (-1) 0 (witness X) = 0 ∧
      ¬ ∃ z : Cochain (singleAt X 0) (singleAt X (-1)) (-2), δ (-2) (-1) z = witness X := by
  constructor
  · exact offDegree_eq_zero X (by omega) _
  · rintro ⟨z, hz⟩
    rw [offDegree_eq_zero X (by omega) z, δ_zero] at hz
    exact witness_not_zero X hX hz.symm

example (k : Type*) [Field k] :
    δ (-1) 0 (witness (ModuleCat.of k k)) = 0 ∧
      ¬ ∃ z : Cochain (singleAt (ModuleCat.of k k) 0)
          (singleAt (ModuleCat.of k k) (-1)) (-2),
        δ (-2) (-1) z = witness (ModuleCat.of k k) := by
  apply witness_cycle_not_boundary
  intro h
  have eval := congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k k => f.hom (1 : k)) h
  simp at eval

end GLCFoundations
