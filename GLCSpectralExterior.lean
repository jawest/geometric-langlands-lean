import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Tactic.NormNum

/-!
# Exterior algebra on one cohomological generator

The total ring is the dual numbers. We specify the homogeneous pieces,
Koszul signs and augmentation explicitly. All differentials raise degree.
-/

open DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
variable (k : Type u) [Field k]

def sign (i : ℤ) : k := (-1 : k) ^ i

theorem sign_succ (i : ℤ) : sign k (i+1) = -sign k i := by
  simp [sign, zpow_add₀ (neg_ne_zero.mpr (one_ne_zero : (1 : k) ≠ 0))]

def part (i : ℤ) : Submodule k k[ε] where
  carrier := {a | (i ≠ 0 → a.fst = 0) ∧ (i ≠ -1 → a.snd = 0)}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    exact ⟨fun h => by simp [ha.1 h, hb.1 h], fun h => by simp [ha.2 h, hb.2 h]⟩
  smul_mem' := by
    intro r a ha
    exact ⟨fun h => by simp [ha.1 h], fun h => by simp [ha.2 h]⟩

def aug : k[ε] →ₐ[k] k := TrivSqZeroExt.fstHom k k k

theorem aug_fst (a : k[ε]) : aug k a = a.fst := rfl

theorem generators : (1 : k[ε]) ∈ part k 0 ∧ (ε : k[ε]) ∈ part k (-1) ∧
    (ε : k[ε]) ≠ 0 ∧ (ε : k[ε]) * ε = 0 ∧ aug k ε = 0 := by
  refine ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ?_, by simp, rfl⟩
  intro h
  simpa using congrArg TrivSqZeroExt.snd h

theorem coordinates (a : k[ε]) (x y : k) :
    a = x • (1 : k[ε]) + y • ε ↔ a.fst = x ∧ a.snd = y := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨rfl, rfl⟩
    apply TrivSqZeroExt.ext <;> simp

theorem graded_mul {i j : ℤ} {a b : k[ε]} (ha : a ∈ part k i) (hb : b ∈ part k j) :
    a * b ∈ part k (i+j) := by
  constructor
  · intro h
    by_cases hi : i = 0
    · simp [hb.1 (by omega)]
    · simp [ha.1 hi]
  · intro h
    rw [DualNumber.snd_mul]
    refine (congrArg₂ (· + ·) (show a.fst * b.snd = 0 from ?_) (show a.snd * b.fst = 0 from ?_)).trans (add_zero 0)
    · by_cases hi : i = 0
      · simp [hb.2 (by omega)]
      · simp [ha.1 hi]
    · by_cases hj : j = 0
      · simp [ha.2 (by omega)]
      · simp [hb.1 hj]

theorem koszul {i j : ℤ} {a b : k[ε]} (ha : a ∈ part k i) (hb : b ∈ part k j) :
    a * b = sign k (i*j) • (b * a) := by
  by_cases hi : i = 0
  · simp [hi, sign, mul_comm]
  by_cases hj : j = 0
  · simp [hj, sign, mul_comm]
  have h : a * b = 0 := by
    apply TrivSqZeroExt.ext <;> simp [ha.1 hi, hb.1 hj]
  rw [mul_comm b, h, smul_zero]

def dA : Module.End k k[ε] := 0

theorem dg_laws {i : ℤ} {a : k[ε]} (ha : a ∈ part k i) (b : k[ε]) :
    dA k a ∈ part k (i+1) ∧ dA k (dA k a) = 0 ∧
    dA k (a*b) = dA k a * b + sign k i • (a * dA k b) ∧
    aug k (dA k a) = 0 ∧ (i ≠ 0 → aug k a = 0) := by
  simp [dA, aug_fst]
  exact ha.1

/-- The free total module, with one copy of the exterior algebra at each even shift. -/
abbrev P := ℕ →₀ k[ε]

def gen (n : ℕ) : P k := Finsupp.single n 1

theorem free_basis : ∃ b : Basis ℕ k[ε] (P k), ∀ n, b n = gen k n :=
  ⟨Finsupp.basisSingleOne, fun _ => rfl⟩

def piece (i : ℤ) : Submodule k (P k) where
  carrier := {x | ∀ n : ℕ, x n ∈ part k (i + 2 * n)}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' := fun hx hy n => Submodule.add_mem _ (hx n) (hy n)
  smul_mem' := fun r _ hx n => Submodule.smul_mem _ r (hx n)

theorem gen_degree (n : ℕ) : gen k n ∈ piece k (-2 * n) := by
  intro m
  rw [gen, Finsupp.single_apply]
  split
  · next h => rw [show -2 * (n : ℤ) + 2*m = 0 by omega]; exact (generators k).1
  · exact Submodule.zero_mem _

theorem action_degree {i j : ℤ} {a : k[ε]} {x : P k} (ha : a ∈ part k i)
    (hx : x ∈ piece k j) : a • x ∈ piece k (i+j) := by
  intro n
  rw [Finsupp.smul_apply, smul_eq_mul, add_assoc]
  exact graded_mul k ha (hx n)

end
end GLCSpectral
