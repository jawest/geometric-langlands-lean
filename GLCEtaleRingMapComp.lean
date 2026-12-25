import Mathlib.RingTheory.Etale.Basic

namespace GLCJet.EtaleTensor
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true

variable {P Q R : Type u} [CommRing P] [CommRing Q] [CommRing R]

theorem formallyEtale_ringEquiv (e : P ≃+* Q) : e.toRingHom.FormallyEtale := by
  letI := e.toRingHom.toAlgebra
  letI : Algebra.FormallyEtale P P := by
    constructor
    intro B _ _ I _
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun f => ⟨Algebra.ofId P B, Subsingleton.elim _ f⟩⟩
  let e' : P ≃ₐ[P] Q := { e with commutes' := fun _ => rfl }
  exact Algebra.FormallyEtale.of_equiv e'

theorem formallyEtale_comp_ringHom (f : P →+* Q) (g : Q →+* R)
    (hf : f.FormallyEtale) (hg : g.FormallyEtale) : (g.comp f).FormallyEtale := by
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI := (g.comp f).toAlgebra
  letI : IsScalarTower P Q R := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra.FormallyEtale P Q := hf
  letI : Algebra.FormallyEtale Q R := hg
  exact Algebra.FormallyEtale.comp P Q R

end
end GLCJet.EtaleTensor
