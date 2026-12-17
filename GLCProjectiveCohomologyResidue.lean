import GLCProjectiveCohomologyComparison
import GLCProjectiveLineDeRhamGroups

/-! The section bounds and the normalized residue in actual additive sheaf cohomology. -/

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace GLC1.ProjectiveLine.Cohomology
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

open AlgebraicGeometry TwoChart Equalizer
open scoped Sections
variable (k : Type u) [Field k]

def zeroth_degree (n : ℕ) : twistH k n 0 ≃+ Polynomial.degreeLE k n :=
  (degreeZero (underlying (sheaf k n))).trans (Sections.globalDegreeEquiv k n).toAddEquiv

theorem zeroth_negative {z : ℤ} (hz : z < 0) : Subsingleton (twistH k z 0) := by
  constructor
  intro x y
  apply (degreeZero (underlying (sheaf k z))).injective
  exact (Sections.global_negative k hz _).trans (Sections.global_negative k hz _).symm

theorem first_zero_iff (z : ℤ) : Subsingleton (twistH k z 1) ↔ -1 ≤ z := by
  constructor
  · intro h
    by_contra! hz
    have he := congrArg (coordinates k z)
      (h.elim (delta k z (DeRham.dlog k)) 0)
    have hc := congrFun he ⟨-1, hz, by decide⟩
    rw [coordinates_delta, map_zero] at hc
    exact one_ne_zero ((DeRham.residue_dlog k).symm.trans hc)
  · intro hz
    constructor
    intro x y
    apply (coordinates k z).injective
    funext m
    obtain ⟨h, h'⟩ := m.property
    omega

/-- Evaluation at the only exponent strictly between −2 and 0. -/
def residueTrace : twistH k (-2) 1 ≃+ k := (coordinates k (-2)).trans
  { toFun := fun f => f ⟨-1, by constructor <;> decide⟩
    invFun := fun a _ => a
    left_inv := by
      intro f
      funext m
      apply congrArg f
      apply Subtype.ext
      obtain ⟨h, h'⟩ := m.property
      change (-1 : ℤ) = m.val
      omega
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl }

theorem residueTrace_delta (s : Cech.Intersection k) :
    residueTrace k (delta k (-2) s) = DeRham.residue k s :=
  coordinates_delta k (-2) s ⟨-1, by constructor <;> decide⟩

theorem residueTrace_dlog : residueTrace k (delta k (-2) (DeRham.dlog k)) = 1 :=
  (residueTrace_delta k _).trans (DeRham.residue_dlog k)

end
end GLC1.ProjectiveLine.Cohomology
