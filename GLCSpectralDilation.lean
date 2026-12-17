import GLCSpectralDG

/-!
# Restriction along a dilation of the exterior generator

The chain lift goes from the original semifree resolution to the restricted
one. Its weight on ε eₙ is one higher than its weight on eₙ. Precomposition
therefore acts by t^n on the degree-2n maps to the augmentation.
-/

open CategoryTheory DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
variable {k : Type u} [Field k]

def dilation (t : k) : k[ε] →ₐ[k] k[ε] where
  toFun a := ⟨a.fst, t * a.snd⟩
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' a b := by apply TrivSqZeroExt.ext <;> simp [mul_add]
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · rfl
    · rw [DualNumber.snd_mul, DualNumber.snd_mul]
      change t * (a.fst * b.snd + a.snd * b.fst) = a.fst * (t * b.snd) + t * a.snd * b.fst
      rw [mul_add, mul_left_comm, mul_assoc t a.snd]
  commutes' _ := TrivSqZeroExt.ext rfl (mul_zero t)

theorem dilation_eps (t : k) : dilation t ε = t • ε := by
  apply TrivSqZeroExt.ext <;> simp [dilation]

theorem dilation_part (t : k) {j : ℤ} {a : k[ε]} (ha : a ∈ part k j) :
    dilation t a ∈ part k j :=
  ⟨ha.1, fun h => by change t * a.snd = 0; rw [ha.2 h, mul_zero]⟩

theorem dilation_aug (t : k) (a : k[ε]) : aug k (dilation t a) = aug k a := rfl

/-- Restriction multiplies the action by t and keeps the differential. -/
abbrev restrictDG (t : k) (X : DG k) : DG k where
  V := X.V
  M := {
    X.M with
    act := t • X.M.act
    down := fun j x hx => Submodule.smul_mem _ _ (X.M.down j x hx)
    aa := fun x => by simp [X.M.aa]
    da := fun x => by simp [X.M.da] }
  generate := X.generate
  separate := X.separate

def restrictFunctor (t : k) : DG k ⥤ DG k where
  obj := restrictDG t
  map f := ⟨f.val, f.property.1, fun x => by
    change f.val (t • _) = t • _
    rw [map_smul, f.property.2.1], f.property.2.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def chainLift (t : k) : Module.End k (P k) where
  toFun x := Finsupp.onFinset x.support (fun n => t^n • dilation t (x n)) fun n hn =>
    Finsupp.mem_support_iff.mpr fun e => hn (by simp only [e, map_zero, smul_zero])
  map_add' x y := by
    apply Finsupp.ext
    intro n
    change t^n • dilation t (x n + y n) = t^n • dilation t (x n) + t^n • dilation t (y n)
    rw [map_add, smul_add]
  map_smul' r x := by
    apply Finsupp.ext
    intro n
    change t^n • dilation t (r • x n) = r • t^n • dilation t (x n)
    rw [map_smul, smul_comm]

theorem chainLift_apply (t : k) (x : P k) (n : ℕ) :
    chainLift t x n = t^n • dilation t (x n) := rfl

theorem chainLift_gen (t : k) (n : ℕ) : chainLift t (gen k n) = t^n • gen k n := by
  apply Finsupp.ext
  intro i
  rw [chainLift_apply, Finsupp.smul_apply, gen, Finsupp.single_apply]
  split <;> simp_all

theorem chainLift_scalar (t : k) (a : k[ε]) (x : P k) :
    chainLift t (a • x) = dilation t a • chainLift t x := by
  apply Finsupp.ext
  intro n
  rw [chainLift_apply, Finsupp.smul_apply, Finsupp.smul_apply, chainLift_apply,
    smul_eq_mul, map_mul, smul_eq_mul, mul_smul_comm]

theorem chainLift_odd (t : k) (n : ℕ) :
    chainLift t ((ε : k[ε]) • gen k n) = t^(n+1) • ((ε : k[ε]) • gen k n) := by
  rw [chainLift_scalar, dilation_eps, chainLift_gen, smul_assoc, smul_comm (ε : k[ε]),
    smul_smul, pow_succ', mul_comm t]

theorem chainLift_d (t : k) (x : P k) : chainLift t (d k x) = d k (chainLift t x) := by
  apply Finsupp.ext
  intro n
  rw [chainLift_apply, d_apply, d_apply, chainLift_apply, map_mul, dilation_eps,
    smul_mul_assoc, smul_smul, pow_succ, mul_smul_comm]

def liftRestriction (t : k) : resolved k ⟶ (restrictFunctor t).obj (resolved k) :=
  ⟨chainLift t, fun _ _ hx n => Submodule.smul_mem _ _ (dilation_part t (hx n)),
    fun x => by
      change chainLift t ((ε : k[ε]) • x) = t • ((ε : k[ε]) • chainLift t x)
      rw [chainLift_scalar, dilation_eps, smul_assoc], chainLift_d t⟩

theorem chainLift_coeff (t : k) (n : ℕ) (x : P k) :
    coeff k n (chainLift t x) = t^n * coeff k n x := rfl

theorem chainLift_aug (t : k) (x : P k) : proj k (chainLift t x) = proj k x := by
  rw [proj, chainLift_coeff, pow_zero, one_mul]


theorem restrict_qis (t : k) {X Y : DG k} (f : X ⟶ Y) :
    qis k ((restrictFunctor t).map f) ↔ qis k f := Iff.rfl

/-- Apply restriction to a map to the augmentation and precompose with
the lift. The augmentation itself is unchanged by restriction. -/
def restrictBase (t : k) {i : ℤ} (f : toBase k i) : toBase k i :=
  ⟨f.val.comp (chainLift t), fun j x hx hj => f.property.1 j _ (fun n =>
    Submodule.smul_mem _ _ (dilation_part t (hx n))) hj, fun a x => by
      rw [LinearMap.comp_apply, chainLift_scalar, f.property.2, dilation_aug]
      rfl⟩

theorem restrictBase_scale (t : k) (n : ℕ) (f : toBase k (2*n)) :
    restrictBase t f = t^n • f := by
  apply (evenHom k n).injective
  change f.val (chainLift t (gen k n)) = t^n • f.val (gen k n)
  rw [chainLift_gen, map_smul]

end
end GLCSpectral
