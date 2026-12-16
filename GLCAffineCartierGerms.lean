import GLCAffineCartierModel

/-!
# Extending an additive operator linear over p-th powers

For a fraction m/s, clear sᵖ instead of s. The same device handles
possible torsion when comparing two representatives. This works over a
polynomial or Laurent ring, with no finiteness condition on the module.
-/

namespace GLCAffineCartier.Regular
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

structure Operator (R : Type u) [CommRing R] (p : ℕ) (M : Type u)
    [AddCommGroup M] [Module R M] where
  op : M →+ M
  power : ∀ (r : R) (x : M), op (r ^ p • x) = r ^ p • op x

namespace Operator
variable {R : Type u} [CommRing R] {p : ℕ} [NeZero p]
  {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (D : Operator R p M) (S : Submonoid R) (f : M →ₗ[R] N) [IsLocalizedModule S f]

omit [NeZero p] in
include f in
theorem cancel (t : S) {x y : N} (h : (t : R) ^ p • x = (t : R) ^ p • y) : x = y :=
  (IsLocalizedModule.smul_inj f (t ^ p) x y).mp h

omit [NeZero p] in
theorem raise (n : ℕ) [NeZero n] (s : R) (x : N) :
    s ^ (n - 1) • s • x = s ^ n • x := by
  rw [← mul_smul, ← pow_succ, Nat.sub_add_cancel (NeZero.pos n)]

theorem clear (n : ℕ) [NeZero n] (y : N) :
    ∃ t : S, ∃ x, (t : R) ^ n • y = f x := by
  obtain ⟨⟨x, t⟩, e⟩ := IsLocalizedModule.surj S f y
  refine ⟨t, (t : R) ^ (n - 1) • x, ?_⟩
  rw [map_smul, ← raise n]
  exact congrArg (fun z : N => (t : R) ^ (n - 1) • z) e

include S in
private theorem respect {x y : M} (h : f x = f y) : f (D.op x) = f (D.op y) := by
  obtain ⟨s, e⟩ := (IsLocalizedModule.eq_iff_exists S f).mp h
  have e' : (s : R) ^ p • x = (s : R) ^ p • y := by
    rw [← raise p, ← raise p]
    exact congrArg (fun z : M => (s : R) ^ (p - 1) • z) e
  apply cancel (p := p) S f s
  rw [← map_smul f, ← map_smul f, ← D.power, ← D.power, e']

private theorem exists_value (y : N) :
    ∃ z : N, ∀ (s : S) (m : M), (s : R) ^ p • y = f m → (s : R) ^ p • z = f (D.op m) := by
  obtain ⟨t, x, e⟩ := clear S f p y
  refine ⟨IsLocalizedModule.mk' f (D.op x) (t ^ p), fun s m h => ?_⟩
  have he : f ((s : R) ^ p • x) = f ((t : R) ^ p • m) := by
    rw [map_smul, map_smul, ← e, ← h, smul_comm]
  have r := D.respect S f he
  rw [D.power, D.power, map_smul, map_smul] at r
  apply cancel (p := p) S f t
  rw [smul_comm]
  exact (congrArg (fun z : N => (s : R) ^ p • z)
    (show (t : R) ^ p • IsLocalizedModule.mk' f (D.op x) (t ^ p) = f (D.op x) from
      IsLocalizedModule.mk'_cancel' f (D.op x) (t ^ p))).trans r

def value (y : N) : N := (D.exists_value S f y).choose

theorem cleared {y : N} (t : S) (x : M) (h : (t : R) ^ p • y = f x) :
    (t : R) ^ p • D.value S f y = f (D.op x) :=
  (D.exists_value S f y).choose_spec t x h

theorem numerator (x : M) : D.value S f (f x) = f (D.op x) := by
  simpa only [Submonoid.coe_one, one_pow, one_smul] using
    D.cleared S f (y := f x) 1 x (by simp)

theorem smul (a : R) (y : N) : D.value S f (a ^ p • y) = a ^ p • D.value S f y := by
  obtain ⟨s, x, e⟩ := clear S f p y
  apply cancel (p := p) S f s
  rw [D.cleared S f s (a ^ p • x) (by rw [map_smul, ← e, smul_comm]),
    smul_comm, D.cleared S f s x e, D.power, map_smul]

theorem add (x y : N) : D.value S f (x + y) = D.value S f x + D.value S f y := by
  obtain ⟨s, a, e⟩ := clear S f p x
  obtain ⟨t, b, h⟩ := clear S f p y
  have hx : ((s * t : S) : R) ^ p • x = f ((t : R) ^ p • a) := by
    rw [Submonoid.coe_mul, mul_comm, mul_pow, mul_smul, e, map_smul]
  have hy : ((s * t : S) : R) ^ p • y = f ((s : R) ^ p • b) := by
    rw [Submonoid.coe_mul, mul_pow, mul_smul, h, map_smul]
  apply cancel (p := p) S f (s * t)
  rw [smul_add, D.cleared S f _ _ hx, D.cleared S f _ _ hy,
    D.cleared S f (s * t) ((t : R) ^ p • a + (s : R) ^ p • b)
      (by rw [smul_add, hx, hy, map_add]), map_add, map_add]

theorem nil (h : ∀ x, D.op^[p] x = 0) (y : N) : (D.value S f)^[p] y = 0 := by
  obtain ⟨s, x, e⟩ := clear S f p y
  have r : Function.Semiconj f D.op (D.value S f) := fun m => (D.numerator S f m).symm
  have t : Function.Commute (D.value S f) (fun z => (s : R) ^ p • z) := D.smul S f s
  apply cancel (p := p) S f s
  rw [smul_zero]
  exact (t.iterate_left p y).symm.trans (by rw [e, ← r.iterate_right p x, h, map_zero])

theorem leibniz (d : R → R)
    (h : ∀ a x, D.op (a • x) = d a • x + a • D.op x) (a : R) (y : N) :
    D.value S f (a • y) = d a • y + a • D.value S f y := by
  obtain ⟨s, x, e⟩ := clear S f p y
  apply cancel (p := p) S f s
  rw [← D.smul S f, smul_add, smul_comm _ a y, smul_comm _ (d a) y,
    smul_comm _ a (D.value S f y), ← D.smul S f, e, ← map_smul,
    D.numerator, D.numerator, h, map_add, map_smul, map_smul]

end Operator
end
end GLCAffineCartier.Regular
