import GLCCurveConnectionGlue
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Connection gluing for a prescribed finite projective module

Differentiate in a finite free module and project back along a splitting.
This gives the auxiliary connection required by effective_connection. Only
the resulting operator with prescribed local restrictions is unique.
-/

open TensorProduct KaehlerDifferential GLCCurveModuleGlue
namespace GLCCurveConnectionGlue
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000

variable (k : Type u) {A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  {M : Type v} [AddCommGroup M] [Module A M]

section Retract
variable {N : Type w} [AddCommGroup N] [Module A N]
  (i : M →ₗ[A] N) (p : N →ₗ[A] M) (C : N →+ (Ω[A⁄k] ⊗[A] N))

/-- Neither splitting map needs to be horizontal. -/
def project : M →+ (Ω[A⁄k] ⊗[A] M) :=
  (TensorProduct.map (LinearMap.id : Ω[A⁄k] →ₗ[A] Ω[A⁄k]) p).toAddMonoidHom.comp
    (C.comp i.toAddMonoidHom)

theorem project_leibniz (split : p.comp i = LinearMap.id) (h : Leibniz k A N C) :
    Leibniz k A M (project k i p C) := by
  intro a m
  let f := TensorProduct.map (LinearMap.id : Ω[A⁄k] →ₗ[A] Ω[A⁄k]) p
  change f (C (i (a • m))) = a • f (C (i m)) + _
  have hp : p (i m) = m := LinearMap.congr_fun split m
  rw [i.map_smul, h, map_add, map_smul]
  simp only [f, TensorProduct.map_tmul, LinearMap.id_apply, hp]

end Retract

section Free
variable (A) (n : ℕ)

def coordinate : (Fin n → A) →+ (Ω[A⁄k] ⊗[A] (Fin n → A)) where
  toFun x := ∑ j, D k A (x j) ⊗ₜ[A] Pi.basisFun A (Fin n) j
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, map_add, add_tmul, Finset.sum_add_distrib]

theorem coordinate_apply (x : Fin n → A) : coordinate k A n x =
    ∑ j, D k A (x j) ⊗ₜ[A] Pi.basisFun A (Fin n) j := rfl

theorem coordinate_leibniz : Leibniz k A (Fin n → A) (coordinate k A n) := by
  intro a x
  have hx : (∑ j, x j • Pi.basisFun A (Fin n) j) = x := by
    simpa only [Pi.basisFun_repr] using (Pi.basisFun A (Fin n)).sum_repr x
  conv_rhs => rhs; rw [← hx, tmul_sum]
  simp only [coordinate_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz,
    add_tmul, Finset.sum_add_distrib, Finset.smul_sum, tmul_smul, TensorProduct.smul_tmul']

end Free

theorem project_coordinate_apply {n : ℕ} (i : M →ₗ[A] (Fin n → A))
    (p : (Fin n → A) →ₗ[A] M) (m : M) :
    project k i p (coordinate k A n) m =
      ∑ j, D k A (i m j) ⊗ₜ[A] p (Pi.basisFun A (Fin n) j) := by
  change TensorProduct.map (LinearMap.id : Ω[A⁄k] →ₗ[A] Ω[A⁄k]) p
    (∑ j, D k A (i m j) ⊗ₜ[A] Pi.basisFun A (Fin n) j) = _
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply]

theorem exists_connection (A : Type u) [CommRing A] [Algebra k A]
    (M : Type v) [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Projective A M] :
    ∃ C, Leibniz k A M C := by
  obtain ⟨n,p,hp⟩ := Module.Finite.exists_fin' A M
  obtain ⟨i,hi⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  exact ⟨_, project_leibniz k i p _ hi (coordinate_leibniz k A n)⟩

variable {k} [Module.Finite A M] [Module.Projective A M]
variable {s : Set A} [Finite s]
variable (B : s → Type u) [∀ r, CommRing (B r)] [∀ r, Algebra k (B r)]
  [∀ r, Algebra A (B r)] [∀ r, IsScalarTower k A (B r)]
  [∀ r : s, IsLocalization (.powers r.val) (B r)]
local notation "π₁" => (fun r : s => forms k A M (B r))

/-- The chart modules, bundle identifications and compatible local connections
determine a unique connection, with no reference operator or splitting as input. -/
theorem effective_projective {P : s → Type*} [∀ r, AddCommGroup (P r)]
    [∀ r, Module (B r) (P r)] (hs : Ideal.span s = ⊤)
    (e : ∀ r, (B r ⊗[A] M) ≃ₗ[B r] P r)
    (F : ∀ r, P r →+ (Ω[B r⁄k] ⊗[B r] P r)) (hF : ∀ r, Leibniz k (B r) (P r) (F r))
    (h : ∀ m, Matches π₁ (fun r => onGenerators k A M (B r)
      (reframe k A M (B r) (e r) (F r)) m)) :
    ∃! op : M →+ (Ω[A⁄k] ⊗[A] M), Leibniz k A M op ∧
      ∀ (r : s) (b : B r) (m : M),
        AlgebraTensorModule.cancelBaseChange A (B r) (B r) (Ω[B r⁄k]) M
          (reframe k A M (B r) (e r) (F r) (b ⊗ₜ[A] m)) =
        b • forms k A M (B r) (op m) + D k (B r) b ⊗ₜ[A] m := by
  obtain ⟨C,hC⟩ := exists_connection k A M
  exact effective_connection B C hC hs e F hF h

end
end GLCCurveConnectionGlue
