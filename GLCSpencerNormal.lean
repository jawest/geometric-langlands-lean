import GLCLaurentInversion
import Mathlib.LinearAlgebra.Isomorphisms

/-! Right division by the derivative in the actual finite-order rings on the two affine coordinates and their common Laurent overlap. -/

namespace GLCSpencer
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

open GLCLaurent LaurentPolynomial
variable (k : Type u) [Field k] [CharZero k]
local notation "P" => Polynomial k
local notation "L" => LaurentPolynomial k
local notation "A" => GLCPolynomialWeyl.finiteOrder k
local notation "B" => GLCLaurent.finiteOrder k

def dP : A := ⟨GLCPolynomialWeyl.ordinary k (GLCPolynomialWeyl.D k),
  GLCPolynomialWeyl.ordinary_mem k _⟩

def dL : B := ⟨(deriv k).toLinearMap, 1, order_deriv k⟩

def mulP : P →ₐ[k] A := (GLCPolynomialWeyl.mult k).codRestrict A
  (fun p => ⟨0, GLCPolynomialWeyl.mult_order_zero k p⟩)

def mulL : L →ₐ[k] B := (mult k).codRestrict B (fun p => ⟨0,mult_order_zero k p⟩)

omit [CharZero k] in
theorem dP_apply (p : P) : (dP k).val p = Polynomial.derivative p :=
  GLCPolynomialWeyl.ordinary_D k p

theorem restrict_d : restrict k (dP k) = dL k :=
  (restrict_unique k _ _ (fun p => by rw [dP_apply]; exact deriv_polynomial k p)).symm

theorem restrict_mul (p : P) : restrict k (mulP k p) = mulL k p.toLaurent :=
  (restrict_unique k _ _ (fun q => (map_mul Polynomial.toLaurent p q).symm)).symm

def ordered (n : ℕ) (a : ℕ → L) : B :=
  ∑ j ∈ Finset.range (n+1), mulL k (a j) * dL k ^ j

omit [CharZero k] in
theorem ordered_val (n : ℕ) (a : ℕ → L) : (ordered k n a).val = expansion k n a := by
  change (B).val (ordered k n a) = _
  simp only [ordered, map_sum, map_mul, map_pow]
  rfl

theorem ordered_normal (F : B) : ∃ n, ordered k n (coefficient k F.val) = F := by
  obtain ⟨n,h⟩ := F.property
  exact ⟨n,Subtype.ext ((ordered_val k _ _).trans (normal_form k h))⟩

theorem ordered_read (n : ℕ) (a : ℕ → L) (j : ℕ) (h : j ≤ n) :
    coefficient k (ordered k n a).val j = a j := by
  rw [ordered_val, coefficient_expansion _ _ _ _ h]

omit [CharZero k] in
theorem ordered_step (n : ℕ) (a : ℕ → L) :
    ordered k (n+1) a = ordered k n (fun j => a (j+1)) * dL k + mulL k (a 0) := by
  unfold ordered
  rw [Finset.sum_range_succ', Finset.sum_mul]
  simp only [pow_zero, mul_one, pow_succ, mul_assoc]

theorem coefficient_right (F : B) (j : ℕ) :
    coefficient k (F * dL k).val (j+1) = coefficient k F.val j := by
  obtain ⟨n,h⟩ := F.property
  let N := max j n
  let a := coefficient k F.val
  let b : ℕ → L := fun i => Nat.casesOn (motive := fun _ => L) i 0 a
  have e : ordered k N a = F := Subtype.ext ((ordered_val k _ _).trans
    (normal_form k (order_mono k (le_max_right j n) h)))
  have t : ordered k (N+1) b = F * dL k := by
    rw [ordered_step]
    change ordered k N a * dL k + mulL k 0 = _
    rw [e,map_zero,add_zero]
  rw [← t, ordered_read _ _ _ _ (Nat.succ_le_succ (le_max_left j n))]

theorem injective_L : Function.Injective (fun F : B => F * dL k) := by
  intro F G h
  have e : coefficient k F.val = coefficient k G.val := by
    funext j
    rw [← coefficient_right, ← coefficient_right k G, show F * dL k = G * dL k from h]
  obtain ⟨n,hf⟩ := F.property
  obtain ⟨m,hg⟩ := G.property
  apply Subtype.ext
  exact (normal_form k (order_mono k (le_max_left n m) hf)).symm.trans
    ((congrArg (expansion k (max n m)) e).trans
      (normal_form k (order_mono k (le_max_right n m) hg)))

end
end GLCSpencer
