import GLCFirstJetsComparison

open TensorProduct KaehlerDifferential
namespace GLCJet.Diagonal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 550000

variable (k A M : Type u) [CommRing k] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module A M]

/-- Splittings of the actual first-principal-parts augmentation, linear
for the second action. -/
def ActualSplittings :=
  {f : M →ₗ[A] RightPrincipalParts k A M // ∀ m, augmentationTensor k A M (f m) = m}

def actualSplittingsEquiv : ActualSplittings k A M ≃ Splittings k A M where
  toFun f := ⟨(jetComparison k A M).toLinearMap.comp f.val, by
    ext m
    change projection k A M (jetComparison k A M (f.val m)) = m
    rw [comparison_augmentation, f.property]⟩
  invFun f := ⟨(jetComparison k A M).symm.toLinearMap.comp f.val, by
    intro m
    change augmentationTensor k A M ((jetComparison k A M).symm (f.val m)) = m
    rw [← comparison_augmentation, LinearEquiv.apply_symm_apply]
    exact LinearMap.congr_fun f.property m⟩
  left_inv f := by
    apply Subtype.ext
    ext m
    exact (jetComparison k A M).symm_apply_apply (f.val m)
  right_inv f := by
    apply Subtype.ext
    ext m
    exact (jetComparison k A M).apply_symm_apply (f.val m)

/-- This is an affine first-order statement. Higher stratifications and
crystals are not asserted. -/
def connectionEquivActualSplittings :
    Connections k A M ≃ ActualSplittings k A M :=
  (connectionEquivSplittings k A M).trans (actualSplittingsEquiv k A M).symm

end
end GLCJet.Diagonal
