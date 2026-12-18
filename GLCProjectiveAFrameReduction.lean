import GLCProjectiveAFramePresentation

/-! The quotient coordinate on the projective module of actual global sections reads exactly the given reduced sheaf trivialization. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.AFrame
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open Polynomial TwoChart InfLine
variable {k : Type u} [Field k]
local notation "𝒪" X => SheafOfModules.unit (Scheme.ringCatSheaf X)
local notation "A" => DualNumber k[X]
local notation "T" => Spec (CommRingCat.of A)
local notation "R" => Spec (CommRingCat.of k[X])
local notation "ι₀" => fiber k

section
variable {B C N : Type u} [CommRing B] [CommRing C] [AddCommGroup N] [Module B N]

def readBasis (s : Thickening B C) (e : B ≃ₗ[B] N) : Reduction s N where
  read := s.π.toAddMonoidHom.comp e.symm.toLinearMap.toAddMonoidHom
  onto := s.onto.comp e.symm.surjective
  scale a x := by
    change s.π (e.symm (a • x)) = _
    rw [map_smul, smul_eq_mul, map_mul]
    rfl
  ker x := by
    change s.π (e.symm x) = 0 ↔ _
    constructor
    · intro h
      have t := Submodule.smul_mem_smul (RingHom.mem_ker.mpr h)
        (show e 1 ∈ (⊤ : Submodule B N) from Submodule.mem_top)
      rw [← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply] at t
      exact t
    · intro h
      refine Submodule.smul_induction_on h ?_ ?_
      · intro b hb y _
        rw [map_smul, smul_eq_mul, map_mul, RingHom.mem_ker.mp hb, zero_mul]
      · intro y z hy hz
        rw [map_add, map_add, hy, hz, add_zero]
end

open GLCAffineTildeLocalQuotient
variable {M : (Spec (CommRingCat.of (DualNumber k[X]))).Modules}
  (r : (pull (fiber k)).obj M ≅ 𝒪 (Spec (CommRingCat.of k[X])))

variable (L : LocallyLine M)

def quotient : Reduction (thick k[X]) (Global M) := readBasis (thick k[X]) (basis r L)

theorem quotient_value (x : Global M) :
    GLCAffineCartier.Forms.poly ⊤ ((quotient r L).read x) = value r ⊤ x := by
  have h := basis_value r L ((basis r L).symm x)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem read_unique (q : Reduction (thick k[X]) (Global M))
    (h : ∀ x : Global M, GLCAffineCartier.Forms.poly ⊤ (q.read x) = value r ⊤ x) :
    (quotient r L).read = q.read := by
  apply AddMonoidHom.ext
  intro x
  exact (poly_bij k[X]).1 ((quotient_value r L x).trans (h x).symm)

theorem lift_value (m : Lift (quotient r L)) (x : Global M) :
    letI := projective r L
    GLCAffineCartier.Forms.poly ⊤ (((trivialize (quotient r L) m).symm x).fst) = value r ⊤ x := by
  letI := projective r L
  change GLCAffineCartier.Forms.poly ⊤
    ((thick k[X]).π ((trivialize (quotient r L) m).symm x)) = _
  rw [coord_read, quotient_value]

end
end GLC1.ProjectiveLine.AFrame
