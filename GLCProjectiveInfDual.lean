import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.Ring

/-! Ordinary square-zero coefficients. All differentiation is relative to the dual-number base.
The coefficient of ε parametrizes every unit reducing to one, with no smoothness assumption. -/

namespace GLC1.ProjectiveLine.InfLine
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true

variable {R : Type u} [CommRing R]

def tiny (a : R) : DualNumber R := TrivSqZeroExt.inr a

theorem tiny_mul (a b : R) : tiny a * tiny b = 0 :=
  TrivSqZeroExt.inr_mul_inr R a b

theorem tiny_all (A : DualNumber R) (h : A.fst = 0) :
    tiny A.snd = A := TrivSqZeroExt.ext h.symm rfl

def step (a : R) : (DualNumber R)ˣ where
  val := (1, a)
  inv := (1, -a)
  val_inv := TrivSqZeroExt.ext (one_mul _) (by
    change 1 * (-a) + a * 1 = 0
    rw [one_mul, mul_one, neg_add_cancel])
  inv_val := TrivSqZeroExt.ext (one_mul _) (by
    change 1 * a + -a * 1 = 0
    rw [one_mul, mul_one, add_neg_cancel])

theorem step_formula (a : R) : (step a).val = 1 + tiny a :=
  TrivSqZeroExt.ext (add_zero _).symm (zero_add _).symm

theorem step_add (a b : R) : step (a+b) = step a * step b := by
  apply Units.ext
  change (step (a+b)).val = (step a).val * (step b).val
  refine TrivSqZeroExt.ext (one_mul _).symm ?_
  change a+b = 1*b+a*1
  rw [one_mul, mul_one, add_comm]

theorem step_zero : step (0 : R) = 1 := Units.ext rfl

theorem step_neg (a : R) : step (-a) = (step a)⁻¹ := Units.ext rfl

theorem step_injective : Function.Injective (step (R := R)) :=
  fun _ _ h => congrArg (fun t => t.val.snd) h

theorem step_all (t : (DualNumber R)ˣ) (h : t.val.fst = 1) :
    step t.val.snd = t := Units.ext (TrivSqZeroExt.ext h.symm rfl)

/-- Extension coefficient by coefficient, used for both restrictions and derivatives. -/
def extend {S : Type u} [CommRing S] (f : R → S) (s : DualNumber R) : DualNumber S :=
  (f s.fst, f s.snd)

theorem extend_step {S : Type u} [CommRing S] (f : R → S) (h : f 1 = 1) (a : R) :
    extend f (step a).val = (step (f a)).val := TrivSqZeroExt.ext h rfl

theorem extend_tiny {S : Type u} [CommRing S] (f : R → S) (h : f 0 = 0) (a : R) :
    extend f (tiny a) = tiny (f a) := TrivSqZeroExt.ext h rfl

def connection (D : R → R) (A s : DualNumber R) : DualNumber R := extend D s + A*s

def Intertwines (D : R → R) (A B : DualNumber R) (t : (DualNumber R)ˣ) : Prop :=
  ∀ s : DualNumber R, connection D B (t.val * s) = t.val * connection D A s

theorem extended_leibniz (D : R → R) (add : ∀ a b, D (a+b) = D a + D b)
    (mul : ∀ a b, D (a*b) = a*D b + b*D a) (s t : DualNumber R) :
    extend D (s*t) = s * extend D t + t * extend D s := by
  refine TrivSqZeroExt.ext (mul _ _) ?_
  change D (s.fst*t.snd+s.snd*t.fst) =
    s.fst*D t.snd+s.snd*D t.fst + (t.fst*D s.snd+t.snd*D s.fst)
  rw [add, mul, mul]
  ring

theorem connection_rule (D : R → R) (add : ∀ a b, D (a+b) = D a + D b)
    (mul : ∀ a b, D (a*b) = a*D b + b*D a) (A s t : DualNumber R) :
    connection D A (s*t) = s * connection D A t + t * extend D s := by
  unfold connection
  rw [extended_leibniz D add mul]
  ring

theorem intertwines_iff (D : R → R) (add : ∀ a b, D (a+b) = D a + D b)
    (mul : ∀ a b, D (a*b) = a*D b + b*D a) (one : D 1 = 0) (a b f : R) :
    Intertwines D (tiny a) (tiny b) (step f) ↔ a - b = D f := by
  have key (s : DualNumber R) :
      connection D (tiny b) ((step f).val * s) - (step f).val * connection D (tiny a) s =
      s * (extend D (step f).val + tiny b - tiny a) := by
    have h (x : R) : (step f).val * tiny x = tiny x := by
      rw [step_formula, add_mul, one_mul, tiny_mul, add_zero]
    rw [connection_rule D add mul]
    unfold connection
    rw [mul_add, mul_add (step f).val, ← mul_assoc _ (tiny b), ← mul_assoc _ (tiny a), h, h]
    ring
  have e : extend D (step f).val + tiny b - tiny a = 0 ↔ a - b = D f := by
    constructor
    · intro h
      have q : D f + b - a = 0 := congrArg TrivSqZeroExt.snd h
      exact sub_eq_iff_eq_add.mpr (sub_eq_zero.mp q).symm
    · intro h
      refine TrivSqZeroExt.ext ?_ ?_
      · change D 1 + 0 - 0 = 0
        rw [one, add_zero, sub_zero]
      · change D f + b - a = 0
        rw [← h, sub_add_cancel, sub_self]
  constructor
  · intro h
    apply e.mp
    simpa only [h 1, sub_self, one_mul] using (key 1).symm
  · intro h s
    exact sub_eq_zero.mp ((key s).trans (by rw [e.mpr h, mul_zero]))

end
end GLC1.ProjectiveLine.InfLine
