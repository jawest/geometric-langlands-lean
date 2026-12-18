import GLCSpectralShift

/-! A distinct name for the DG shift in the weighted model. -/

namespace GLCSpectral

noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true

variable {k : Type u} [Field k]

abbrev translatedDG (n : ℤ) (A : DG k) : DG k := translated n A

end
end GLCSpectral
