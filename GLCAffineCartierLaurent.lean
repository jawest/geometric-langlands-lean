import GLCAffineCartierOpen
import GLCAffineOperator

/-!
# The regular Laurent line in the punctured Cartier equivalence

Clear denominators by horizontal powers of X^p. The derivative used here
is the extension via Kähler differentials from GLCAffineOperator.
-/

open CategoryTheory Polynomial GLCAffineTaylor GLCAffineOperator GLCAmitsurConnection
namespace GLCAffineCartier.Punctured
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

variable (k : Type u) [Field k] (p : ℕ) [CharP k p] [NeZero p]
local notation "j" => algebraMap k[X] (AwayX k)
local notation "D" => derivAwayX k
local notation "u₀" => IsLocalization.Away.invSelf (S := AwayX k) (X : k[X])

def laurentConnection : Connection (derivative' (R := k)) (AwayX k) where
  op := (D).toLinearMap
  leibniz a x := by
    change D (a • x) = derivative a • x + a • D x
    rw [Algebra.smul_def, Derivation.leibniz, derivAwayX_apply_polynomial,
      smul_eq_mul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def, add_comm, mul_comm x]

/-- Actual substitution on both localizations. -/
def substitute : AwayX k →+* AwayX k :=
  IsLocalization.Away.lift (X : k[X]) (g := (j).comp (expand k p).toRingHom) (by
    change IsUnit (j (expand k p X))
    rw [expand_X, map_pow]
    exact IsLocalization.Away.algebraMap_pow_isUnit X p)

omit [CharP k p] [NeZero p] in
theorem substitute_polynomial (f : k[X]) :
    substitute k p (j f) = j (expand k p f) :=
  IsLocalization.Away.lift_eq _ _ _

omit [CharP k p] [NeZero p] in
theorem substitute_inverse : substitute k p u₀ = u₀ ^ p := by
  apply (IsLocalization.Away.algebraMap_pow_isUnit (S := AwayX k) (X : k[X]) p).mul_right_inj.mp
  rw [← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, ← map_pow, ← expand_X,
    ← substitute_polynomial, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]

omit [NeZero p] in
theorem substitute_horizontal (x : AwayX k) : D (substitute k p x) = 0 := by
  have h (a : k[X]) : D (substitute k p (j a)) = 0 := by
    rw [substitute_polynomial, derivAwayX_apply_polynomial,
      show derivative (expand k p a) = 0 from scalars_closed p ⟨_, a, rfl⟩, map_zero]
  obtain ⟨n, a, e⟩ := IsLocalization.Away.surj (X : k[X]) x
  rw [← map_pow] at e
  have eq := h a
  rw [← e, map_mul, Derivation.leibniz, h, smul_zero, zero_add, smul_eq_mul] at eq
  exact ((IsLocalization.Away.algebraMap_pow_isUnit (S := AwayX k) (X : k[X]) n).map
    (substitute k p) |>.mul_right_inj).mp (by rw [mul_zero, ← map_pow]; exact eq)

/-- Clear a pole of order n by X^(pn), a horizontal denominator. -/
theorem laurent_nilpotent (x : AwayX k) : (D)^[p] x = 0 := by
  obtain ⟨n, a, e⟩ := IsLocalization.Away.surj (X : k[X]) x
  let b := substitute k p (j (X ^ n))
  have hb : b = j X ^ (p * n) := by
    dsimp [b]
    rw [substitute_polynomial, map_pow, expand_X, map_pow, map_pow, pow_mul]
  have unit : IsUnit b := hb.symm ▸ IsLocalization.Away.algebraMap_pow_isUnit X _
  have clear : b * x = j (a * X ^ (p * n - n)) := by
    rw [hb, mul_comm, map_mul, map_pow, ← e, mul_assoc, ← pow_add,
      Nat.add_sub_of_le (Nat.le_mul_of_pos_left n (NeZero.pos p))]
  have h : Function.Commute (fun y => b * y) (D) := by
    intro y
    change b * D y = D (b * y)
    rw [Derivation.leibniz, show D b = 0 from substitute_horizontal k p _, smul_zero,
      add_zero, smul_eq_mul]
  have r : Function.Semiconj (j) (regular (derivative' (R := k))).op (D) :=
    fun f => (derivAwayX_apply_polynomial k f).symm
  apply unit.mul_right_inj.mp
  rw [mul_zero]
  exact (h.iterate_right p x).trans (by
    change (D)^[p] (b * x) = 0
    rw [clear, ← r.iterate_right p _, regular_nilpotent, map_zero])

def laurent : (upstairs k p).FullSubcategory where
  obj := { carrier := AwayX k, conn := laurentConnection k, nil := laurent_nilpotent k p }
  property := isLocalizedModule_id (Submonoid.powers (X : k[X])) (AwayX k) (AwayX k)

def baseLaurent : (downstairs k).FullSubcategory where
  obj := ModuleCat.of k[X] (AwayX k)
  property := isLocalizedModule_id (Submonoid.powers (X : k[X])) (AwayX k) (AwayX k)

/-- Substitution into the kernel is linear for the downstairs Laurent module
viewed over k[Y]. -/
def intoHorizontals : baseLaurent k ⟶ (onOpen k p).inverse.obj (laurent k p) :=
  ModuleCat.ofHom (X := (baseLaurent k).obj)
    (Y := (equivalence k p).inverse.obj (laurent k p).obj) {
      toFun := fun x => (show invariant (laurent k p).obj from
        ⟨substitute k p x, substitute_horizontal k p x⟩)
      map_add' := fun x y => Subtype.ext (map_add (substitute k p) x y)
      map_smul' := by
        intro a x
        apply Subtype.ext
        change substitute k p (a • (show AwayX k from x)) =
          expand k p a • substitute k p x
        rw [Algebra.smul_def, map_mul, substitute_polynomial, Algebra.smul_def] }

theorem intoHorizontals_inverse :
    (show invariant (laurent k p).obj from
      (downstairs k).ι.map (intoHorizontals k p) u₀).val = (u₀ ^ p : AwayX k) :=
  substitute_inverse k p

end
end GLCAffineCartier.Punctured
