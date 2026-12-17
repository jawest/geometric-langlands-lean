import GLCTorusPerturbed
import GLCTorusEvenProduct

/-! # Changing a degree-two lift by a nonzero boundary -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCTorusAW
noncomputable section
universe u
open GLCTorusFrame GLCTorusTotal GLCFoundations
variable (k : Type u) [Field k] {m n p q r s t : ℕ}

def perturbation : Z k 2 :=
  ((laurentTotal k).toCycles 1 2).hom ⟨testInput k, testInput_on k⟩

theorem perturbation_grid : readZ k (perturbation k) = D (L k) (testInput k) := by
  let K := laurentTotal k
  let v : K.X 1 := ⟨testInput k, testInput_on k⟩
  change (((K.toCycles 1 2 ≫ K.iCycles 2)).hom v).val = _
  rw [K.toCycles_i, show K.d 1 2 = differential (L k) 1 from total_d _ _]
  rfl

theorem perturbation_zero : cl k (perturbation k) = 0 := by
  rw [zero_iff, perturbation_grid]
  exact Or.inr ⟨1,rfl,testInput k,testInput_on k,rfl⟩

theorem perturbation_nonzero : perturbation k ≠ 0 := by
  intro e
  apply nonzero_boundary k
  rw [← perturbation_grid, e, readZ, map_zero]
  rfl

variable [CharZero k]
def generatorLift : Z k 2 := lifted k (fundamental k 1)
def changedLift : Z k 2 := generatorLift k + perturbation k

theorem changed_ne : changedLift k ≠ generatorLift k :=
  fun e => perturbation_nonzero k (add_left_cancel (e.trans (add_zero _).symm))

theorem changed_class : cl k (changedLift k) = fundamental k 1 := by
  have e : cl k (changedLift k) = cl k (generatorLift k) + cl k (perturbation k) :=
    map_add _ _ _
  rw [e, perturbation_zero, add_zero]
  exact lifted_class k _

theorem changed_product : cl k (cycleProduct k (changedLift k) (generatorLift k)) =
    -fundamental k 2 := by
  have e : cl k (generatorLift k) = fundamental k 1 := lifted_class k _
  have a := arbitrary_cocycles k (m := 1) (n := 1) (changedLift k) (generatorLift k)
  rw [changed_class, e, cup_square] at a
  exact a

end
end GLCTorusAW
