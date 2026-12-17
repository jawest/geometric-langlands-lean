import GLCTorusCycles
import GLCTorusBoundary

/-! # The Alexander–Whitney pairing descends to the actual homology objects -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCTorusAW
noncomputable section
universe u
open GLCTorusFrame GLCTorusTotal GLCFoundations
variable (k : Type u) [Field k] {m n p q r s t : ℕ}

theorem d_boundary (i m : ℕ) (a : (laurentTotal k).X i) :
    Boundary k m ((((laurentTotal k).d i m).hom a).val) := by
  by_cases r : i+1=m
  · subst m
    rw [show (laurentTotal k).d i (i+1) = differential (L k) i from total_d _ _]
    exact Or.inr ⟨i,rfl,a.val,a.property,rfl⟩
  · rw [(laurentTotal k).shape i m r]
    exact Or.inl rfl

theorem zero_iff (x : Z k m) : cl k x = 0 ↔ Boundary k m (readZ k x) := by
  let K := laurentTotal k
  constructor
  · intro h
    let i := (ComplexShape.up ℕ).prev m
    let S := ShortComplex.mk (K.toCycles i m) (K.homologyπ m) (K.toCycles_comp_homologyπ i m)
    have e : S.Exact := S.exact_of_g_is_cokernel (K.homologyIsCokernel i m rfl)
    obtain ⟨a,ha⟩ := S.moduleCat_exact_iff.mp e x h
    have f : readZ k x = ((K.d i m).hom a).val := by
      rw [← K.toCycles_i, ← ha]
      rfl
    rw [f]
    exact d_boundary k i m a
  · rintro (h|⟨i,rfl,a,ha,h⟩)
    · have e : x = 0 := read_injective k m (h.trans (by simp [readZ]))
      rw [e, cl, map_zero]
    let v : K.X i := ⟨a,ha⟩
    have e : (K.toCycles i (i+1)).hom v = x := by
      apply read_injective k
      change (((K.toCycles i (i+1) ≫ K.iCycles (i+1))).hom v).val = _
      rw [K.toCycles_i, show K.d i (i+1) = differential (L k) i from total_d _ _]
      exact h
    rw [← e]
    exact congrArg (fun t => ModuleCat.Hom.hom t v) (K.toCycles_comp_homologyπ i (i+1))

theorem same_class (x y : Z k m) :
    cl k x = cl k y ↔ Boundary k m (readZ k x - readZ k y) := by
  have a : cl k (x-y) = cl k x - cl k y := map_sub _ _ _
  have b : readZ k (x-y) = readZ k x - readZ k y := by
    rw [readZ, map_sub]
    rfl
  rw [← sub_eq_zero, ← a, zero_iff, b]

theorem independence {x x' : Z k m} {y y' : Z k n}
    (h : cl k x = cl k x') (g : cl k y = cl k y') :
    cl k (cycleProduct k x y) = cl k (cycleProduct k x' y') := by
  rw [same_class, cycleProduct_read, cycleProduct_read]
  exact change_representatives k (read_on k x') (read_on k y)
    (read_closed k x') (read_closed k y) ((same_class k x x').mp h) ((same_class k y y').mp g)

def rep (x : Coh k m) := Classical.choose (cl_surjective k m x)

theorem rep_cl (x : Coh k m) : cl k (rep k x) = x := Classical.choose_spec (cl_surjective k m x)

def cohomologyProduct (x : Coh k m) (y : Coh k n) : Coh k (m+n) :=
  cl k (cycleProduct k (rep k x) (rep k y))

theorem product_cl (x : Z k m) (y : Z k n) :
    cohomologyProduct k (cl k x) (cl k y) = cl k (cycleProduct k x y) :=
  independence k (rep_cl k _) (rep_cl k _)

end
end GLCTorusAW
