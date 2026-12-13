import GLCRankOneFiber
import GLCAffineFiniteProjective
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Principal-open rank-one charts from a perfect tensor pairing

A unit-valued pure tensor supplies actual rank-one charts. Expanding
the preimage of 1 in a tensor pairing gives principal opens which cover
all primes. The charts apply to specified modules with a perfect
pairing, not to arbitrary descent data without a pairing.
-/

open TensorProduct GLCAffinePairing GLCAffineFiniteProjective GLCRankOneFiber
open scoped BigOperators
set_option warningAsError true

namespace GLCRankOneOpen

noncomputable section
universe u v w z
variable (A : Type u) (M : Type v) (N : Type w)
  [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Fixing the second factor gives a rank-one chart whenever its pairing
with one element of the first factor is a unit. -/
def chartOfUnit (f : M ⊗[A] N ≃ₗ[A] A) (m : M) (n : N)
    (hu : IsUnit (f (m ⊗ₜ[A] n))) : M ≃ₗ[A] A := by
  let g := (TensorProduct.curry f.toLinearMap).flip n
  apply LinearEquiv.ofBijective g
  constructor
  · intro x y hxy
    have hxy' : x ⊗ₜ[A] n = y ⊗ₜ[A] n := f.injective hxy
    let q := TensorProduct.curry f.toLinearMap m
    have h' := congrArg (fun t => TensorProduct.rid A M (TensorProduct.map LinearMap.id q t)) hxy'
    have hg : (f (m ⊗ₜ[A] n)) • x = (f (m ⊗ₜ[A] n)) • y := by
      simpa only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul,
        q, TensorProduct.curry_apply, LinearEquiv.coe_coe] using h'
    have hi : Function.Bijective (fun x : M => f (m ⊗ₜ[A] n) • x) := hu.smul_bijective
    exact hi.injective hg
  · intro r
    have hs : Function.Bijective (fun a : A => f (m ⊗ₜ[A] n) • a) := hu.smul_bijective
    obtain ⟨a, ha⟩ := hs.surjective r
    refine ⟨a • m, ?_⟩
    rw [map_smul]
    change a * f (m ⊗ₜ[A] n) = r
    exact (mul_comm _ _).trans ha

@[simp] theorem chartOfUnit_apply (f : M ⊗[A] N ≃ₗ[A] A) (m : M) (n : N)
    (hu : IsUnit (f (m ⊗ₜ[A] n))) (x : M) :
    chartOfUnit A M N f m n hu x = f (x ⊗ₜ[A] n) := rfl

/-- One pure tensor equation gives a chart on the principal open defined by its value. -/
def chartAway (f : M ⊗[A] N ≃ₗ[A] A) (m : M) (n : N) :
    let C := Localization.Away (f (m ⊗ₜ[A] n))
    (C ⊗[A] M) ≃ₗ[C] C := by
  let s := f (m ⊗ₜ[A] n)
  let C := Localization.Away s
  let F := extendPairingEquiv A M N C f
  refine chartOfUnit C (C ⊗[A] M) (C ⊗[A] N) F (1 ⊗ₜ[A] m) (1 ⊗ₜ[A] n) ?_
  change IsUnit (F.toLinearMap (((1 : C) ⊗ₜ[A] m) ⊗ₜ[C] ((1 : C) ⊗ₜ[A] n)))
  rw [show F = extendPairingEquiv A M N C f from rfl, extendPairingEquiv_toLinearMap,
    extendPairing_tmul, LinearEquiv.coe_coe, one_mul, one_mul]
  exact IsLocalization.Away.algebraMap_isUnit (S := C) s

@[simp] theorem chartAway_tmul (f : M ⊗[A] N ≃ₗ[A] A) (m : M) (n : N)
    (b : Localization.Away (f (m ⊗ₜ[A] n))) (x : M) :
    chartAway A M N f m n (b ⊗ₜ[A] x) =
      b * algebraMap A (Localization.Away (f (m ⊗ₜ[A] n))) (f (x ⊗ₜ[A] n)) := by
  let C := Localization.Away (f (m ⊗ₜ[A] n))
  change (extendPairingEquiv A M N C f).toLinearMap ((b ⊗ₜ[A] x) ⊗ₜ[C] ((1 : C) ⊗ₜ[A] n)) = _
  rw [extendPairingEquiv_toLinearMap, extendPairing_tmul, LinearEquiv.coe_coe, mul_one]

/-- A finite sum of principal-open coordinates equal to 1 covers every prime. -/
theorem exists_coordinate_notMem (p : Ideal A) [p.IsPrime] {k : ℕ} (s : Fin k → A)
    (hs : (∑ i, s i) = 1) : ∃ i, s i ∉ p := by
  by_contra! h
  have h1 : (1 : A) ∈ p := hs ▸ p.sum_mem (fun i _ => h i)
  exact (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one p).mpr h1)

/-- There is a finite family of chart functions summing to 1; hence their
principal opens cover the spectrum. -/
theorem exists_chart_cover (f : M ⊗[A] N ≃ₗ[A] A) :
    ∃ (k : ℕ) (s : Fin k → A), (∑ i, s i) = 1 ∧
      ∀ i, Nonempty ((Localization.Away (s i) ⊗[A] M) ≃ₗ[Localization.Away (s i)]
        Localization.Away (s i)) := by
  obtain ⟨k, m, n, he⟩ := exists_sum_tmul A M N (f.symm 1)
  refine ⟨k, fun i => f (m i ⊗ₜ[A] n i), ?_, fun i => ⟨chartAway A M N f (m i) (n i)⟩⟩
  rw [← map_sum, ← he, LinearEquiv.apply_symm_apply]

variable (B : Type z) [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
local notation "E[" X "]" => (B ⊗[A] X)

/-- A compatible perfect pairing upstairs gives a principal-open rank-one
cover for the specified base module. -/
theorem exists_chart_cover_of_compatible
    (F : E[M] ⊗[B] E[N] →ₗ[B] B) (h : Compatible A B M N F) (hF : Function.Bijective F) :
    ∃ (k : ℕ) (s : Fin k → A), (∑ i, s i) = 1 ∧
      ∀ i, Nonempty ((Localization.Away (s i) ⊗[A] M) ≃ₗ[Localization.Away (s i)]
        Localization.Away (s i)) :=
  exists_chart_cover A M N (descendPairingEquiv A M N B F h hF)

end
end GLCRankOneOpen
