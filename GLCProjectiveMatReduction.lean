import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-! Cycle quotients for a square-zero differential with a split contraction. This small linear algebra step also applies to the strict kernels. -/

namespace GLC1.ProjectiveLine.MatCup
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000

variable {k : Type u} [Field k] {V W : Type v} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] (D : V →ₗ[k] V)

abbrev Z := LinearMap.ker D

def toCycles (sq : ∀ x, D (D x) = 0) : V →ₗ[k] Z D :=
  D.codRestrict _ fun x => LinearMap.mem_ker.mpr (sq x)

abbrev Classes (sq : ∀ x, D (D x) = 0) := Z D ⧸ LinearMap.range (toCycles D sq)

variable (sq : ∀ x, D (D x) = 0) (p : V →ₗ[k] W) (i : W →ₗ[k] V) (h : V →ₗ[k] V)

def classMk (x : Z D) : Classes D sq := (LinearMap.range (toCycles D sq)).mkQ x

def reduce (pd : ∀ x, p (D x) = 0) : Classes D sq →ₗ[k] W :=
  (LinearMap.range (toCycles D sq)).liftQ (p.comp (Z D).subtype) (by
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (pd x))

def comparison (pd : ∀ x, p (D x) = 0) (di : ∀ a, D (i a) = 0)
    (pi : ∀ a, p (i a) = a) (rh : ∀ x, x = h (D x) + D (h x) + i (p x)) :
    Classes D sq ≃ₗ[k] W := by
  apply LinearEquiv.ofBijective (reduce D sq p pd)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro c
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ c
    intro e
    change p x.val = 0 at e
    have r := rh x.val
    rw [LinearMap.mem_ker.mp x.property, map_zero, zero_add, e, map_zero, add_zero] at r
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨h x.val, Subtype.ext r.symm⟩
  · exact fun a => ⟨Submodule.Quotient.mk (⟨i a, LinearMap.mem_ker.mpr (di a)⟩ : Z D), pi a⟩

end
end GLC1.ProjectiveLine.MatCup
