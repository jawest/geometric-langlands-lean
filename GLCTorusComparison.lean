import GLCTorusVertical
import GLCTorusRetraction

/-! # The normalized total comparison for the torus nerve

Use the vertical retraction on the unnormalized first-quadrant arrays.
Pass the resulting quasi-isomorphism to the normalized summands by
naturality of the Dold–Kan projector, without naturality of the homotopies.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 800000

namespace GLCTorusTotal
noncomputable section
universe u

open GLCTorusFrame
variable (k : Type u) [Field k]

theorem contract_fixed {n : ℕ} (v : E k n) : contract k (fixed k v) = 0 := by
  have h : homotopy k (Finsupp.single (0 : W n) v) = 0 := by
    apply Finsupp.ext
    intro w
    change GLCTorusFrame.interior k (dualWeight k w) (Finsupp.single 0 v w) = 0
    by_cases hw : (0 : W n) = w
    · subst w
      have z : dualWeight k (0 : W n) = 0 := by simp [dualWeight]
      rw [z, GLCTorusFrame.interior, map_zero, LinearMap.zero_apply]
    · rw [Finsupp.single_eq_of_ne hw, map_zero]
  rw [contract_apply, encode_fixed, h, map_zero]

def torusVertical [CharZero k] : Vertical (fullMap (nerveInclusion k)) where
  r p := projectChain k p
  ri p := include_project k p
  h p := chainDeformation k p
  hi p q := by
    change (includeChain k p).f (q+1) ≫ lower k p (q+1) q = 0
    rw [lower_succ]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (contract_fixed k x.val))

def invariantTotal := normalizedTotal (constantNerve k)
def laurentTotal := normalizedTotal (deRhamNerve k)

def totalInclusion : invariantTotal k ⟶ laurentTotal k := onTotals (nerveInclusion k)

theorem column_quasiIso [CharZero k] (p : ℕ) :
    QuasiIso ((normalizedMap (nerveInclusion k)).f p) := by
  letI := nerve_quasiIso k ⦋p⦌
  exact normalized_column_quasiIso (nerveInclusion k) p

theorem inclusion_quasiIso [CharZero k] : QuasiIso (totalInclusion k) :=
  comparison (nerveInclusion k) (liftVertical (torusVertical k))

def cohomologyIso [CharZero k] (n : ℕ) :
    (invariantTotal k).homology n ≅ (laurentTotal k).homology n := by
  letI := inclusion_quasiIso k
  exact asIso (HomologicalComplex.homologyMap (totalInclusion k) n)

end
end GLCTorusTotal
