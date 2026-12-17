import GLCTorusDiagonal

/-! # Reading and constructing actual cycles of the normalized total complex -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCTorusAW
noncomputable section
universe u
open GLCTorusFrame GLCTorusTotal GLCFoundations
variable (k : Type u) [Field k] {m n p q r s t : ℕ}

abbrev Z (m : ℕ) := ↥((laurentTotal k).cycles m)
abbrev Coh (m : ℕ) := ↥((laurentTotal k).homology m)

def readZ (z : Z k m) : Arr k := (((laurentTotal k).iCycles m).hom z).val
def cl (z : Z k m) : Coh k m := ((laurentTotal k).homologyπ m).hom z

theorem read_on (z : Z k m) : On m (readZ k z) :=
  (((laurentTotal k).iCycles m).hom z).property

theorem read_closed (z : Z k m) : D (L k) (readZ k z) = 0 := by
  have h := (laurentTotal k).iCycles_d m (m+1)
  rw [show (laurentTotal k).d m (m+1) = differential (L k) m from total_d _ _] at h
  exact congrArg (fun t => (ModuleCat.Hom.hom t z : (laurentTotal k).X (m+1)).val) h

theorem read_injective (m : ℕ) : Function.Injective (readZ k (m := m)) :=
  fun _ _ e => (ModuleCat.mono_iff_injective ((laurentTotal k).iCycles m)).mp
    inferInstance (Subtype.ext e)

theorem cl_surjective (m : ℕ) : Function.Surjective (cl k (m := m)) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

theorem realizes {x : Arr k} (hx : On m x) (h : D (L k) x = 0) :
    ∃ z : Z k m, readZ k z = x := by
  let K := laurentTotal k
  let S := ShortComplex.mk (K.iCycles m) (K.d m (m+1)) (K.iCycles_d m (m+1))
  have e : S.Exact := S.exact_of_f_is_kernel (K.cyclesIsKernel m (m+1) ((ComplexShape.up ℕ).next_eq' rfl))
  let a : K.X m := ⟨x,hx⟩
  have ha : (K.d m (m+1)).hom a = 0 := by
    rw [show K.d m (m+1) = differential (L k) m from total_d _ _]
    exact Subtype.ext h
  obtain ⟨z,hz⟩ := S.moduleCat_exact_iff.mp e a ha
  exact ⟨z,congrArg Subtype.val hz⟩

def cycleProduct (x : Z k m) (y : Z k n) : Z k (m+n) :=
  Classical.choose (realizes k (product_on k m n _ _)
    (closed k (read_on k x) (read_on k y) (read_closed k x) (read_closed k y)))

theorem cycleProduct_read (x : Z k m) (y : Z k n) :
    readZ k (cycleProduct k x y) = product k m n (readZ k x) (readZ k y) :=
  Classical.choose_spec (realizes k (product_on k m n _ _)
    (closed k (read_on k x) (read_on k y) (read_closed k x) (read_closed k y)))

end
end GLCTorusAW
