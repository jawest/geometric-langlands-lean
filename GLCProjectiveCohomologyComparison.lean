import GLCProjectiveCohomologyVanishing

/-! The canonical map from Čech H¹ to Mathlib's Sheaf.H. The inverse is obtained by exactness and the verified vanishing of the chart term. -/

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace GLC1.ProjectiveLine.Cohomology
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

open AlgebraicGeometry TwoChart Equalizer
open scoped Cech
variable (k : Type u) [Field k] (z : ℤ)

abbrev twistH (n : ℕ) := H (underlying (sheaf k z)) n

def zeroth : twistH k z 0 ≃+ matching k z :=
  (degreeZero (underlying (sheaf k z))).trans (Sections.globalEquiv k z)

def delta : Cech.Intersection k →+ twistH k z 1 :=
  connecting (short_exact k z)

theorem delta_zero (x : Cech.Intersection k) :
    delta k z x = 0 ↔ x ∈ LinearMap.range (Cech.sectionDifference k z) :=
  (connecting_zero (short_exact k z) x).trans (top_range k z x)

def cechMap : Cech.SectionFirst k z →+ twistH k z 1 :=
  QuotientAddGroup.lift (LinearMap.range (Cech.sectionDifference k z)).toAddSubgroup
    (delta k z) (fun x hx => (delta_zero k z x).mpr hx)

theorem cechMap_mk (x : Cech.Intersection k) :
    cechMap k z (Submodule.Quotient.mk x) = delta k z x := rfl

theorem cech_injective : Function.Injective (cechMap k z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [cechMap_mk, delta_zero, Submodule.Quotient.mk_eq_zero]
  exact id

theorem cech_surjective : Function.Surjective (cechMap k z) := by
  intro x
  obtain ⟨a, ha⟩ := connecting_surj (short_exact k z) (charts_acyclic k 0) x
  exact ⟨Submodule.Quotient.mk (show Cech.Intersection k from a), ha⟩

def first : Cech.SectionFirst k z ≃+ twistH k z 1 :=
  AddEquiv.ofBijective (cechMap k z) ⟨cech_injective k z, cech_surjective k z⟩

def coordinates : twistH k z 1 ≃+ (Set.Ioo z (0 : ℤ) → k) :=
  (first k z).symm.trans (Cech.sectionNormalForm k z).toAddEquiv

theorem coordinates_delta (x : Cech.Intersection k) (m : Set.Ioo z (0 : ℤ)) :
    coordinates k z (delta k z x) m = Cech.overlapCoordinate k x m.val := by
  change Cech.sectionNormalForm k z
    ((first k z).symm ((first k z) (Submodule.Quotient.mk x))) m = _
  rw [AddEquiv.symm_apply_apply, Cech.sectionNormalForm_mk]

theorem higher_zero (n : ℕ) : Subsingleton (twistH k z (n + 2)) :=
  vanish_next (short_exact k z) (n + 1) (charts_acyclic k (n + 1)) (overlap_acyclic k n)

end
end GLC1.ProjectiveLine.Cohomology
