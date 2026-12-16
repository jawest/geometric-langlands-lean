import GLCAffineCartierSquares

/-!
# Horizontal denominators in a chart localization

Clearing powers of X can always be replaced by clearing powers of X^p.
The same applies to annihilating torsion in the source module.
-/

open Polynomial GLCAffineTaylor
namespace GLCAffineCartier.Punctured
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

variable {k : Type u} [Field k] (p : ℕ) [NeZero p]
local notation "S₀" => scalars k p
local notation "Sₓ" => Submonoid.powers (X : k[X])
local notation "Y₀" => coordinates k p X
variable {M N : Type u} [AddCommGroup M] [Module k[X] M] [AddCommGroup N] [Module k[X] N]
  (f : M →ₗ[k[X]] N) [IsLocalizedModule (Submonoid.powers (X : k[X])) f]

theorem clear_power (y : N) : ∃ n : ℕ, ∃ x, ((X : k[X]) ^ p) ^ n • y = f x := by
  obtain ⟨⟨x, _, n, rfl⟩, e⟩ := IsLocalizedModule.surj Sₓ f y
  change (X : k[X]) ^ n • y = f x at e
  refine ⟨n, (X : k[X]) ^ (p * n - n) • x, ?_⟩
  rw [map_smul, ← e, ← mul_smul, ← pow_add, Nat.sub_add_cancel
    (Nat.le_mul_of_pos_left n (NeZero.pos p)), pow_mul]

theorem kill_power {x y : M} (h : f x = f y) :
    ∃ n : ℕ, ((X : k[X]) ^ p) ^ n • x = ((X : k[X]) ^ p) ^ n • y := by
  obtain ⟨⟨_, n, rfl⟩, e⟩ := (IsLocalizedModule.eq_iff_exists Sₓ f).mp h
  change (X : k[X]) ^ n • x = (X : k[X]) ^ n • y at e
  refine ⟨n, ?_⟩
  have r := congrArg (fun m : M => (X : k[X]) ^ (p * n - n) • m) e
  simpa only [← mul_smul, ← pow_add,
    Nat.sub_add_cancel (Nat.le_mul_of_pos_left n (NeZero.pos p)), pow_mul] using r

include f in
omit [NeZero p] in
theorem cancel_power (n : ℕ) {x y : N} (h : ((X : k[X]) ^ p) ^ n • x =
    ((X : k[X]) ^ p) ^ n • y) : x = y :=
  (IsLocalizedModule.smul_inj f (⟨_, p * n, pow_mul X p n⟩ : Sₓ) x y).mp h

include f in
theorem local_target : Local k N where
  map_units := IsLocalizedModule.map_units f
  surj' y := ⟨(y, 1), one_smul _ _⟩
  exists_of_eq h := ⟨1, congrArg _ h⟩

theorem coordinate_power (n : ℕ) (x : M) :
    (Y₀ ^ n) • x = ((X : k[X]) ^ p) ^ n • x := by
  change ((Y₀ ^ n : S₀) : k[X]) • x = _
  rw [Subalgebra.coe_pow, coordinates_X]

/-- The same localization over the image of coefficient-preserving substitution. -/
theorem restrict_localization :
    IsLocalizedModule (Submonoid.powers Y₀) (f.restrictScalars S₀) where
  map_units := by
    rintro ⟨_, n, rfl⟩
    rw [Module.End.isUnit_iff]
    change Function.Bijective (fun y : N => Y₀ ^ n • y)
    simp_rw [coordinate_power]
    exact (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units f
      (⟨_, p * n, pow_mul X p n⟩ : Sₓ))
  surj' y := by
    obtain ⟨n, x, e⟩ := clear_power p f y
    exact ⟨(x, ⟨_, n, rfl⟩), (coordinate_power p n y).trans e⟩
  exists_of_eq {x y} h := by
    obtain ⟨n, e⟩ := kill_power p f h
    exact ⟨⟨_, n, rfl⟩, (coordinate_power p n x).trans (e.trans (coordinate_power p n y).symm)⟩

end
end GLCAffineCartier.Punctured
