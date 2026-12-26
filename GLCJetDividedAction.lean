import GLCJetFiniteTranslation

/-! Divided iterates for an additive operator, and the ordered convolution
for a one-direction connection over any rational coefficient ring. -/
namespace GLCJet.OneVariable
open Translation Finset
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000

section
variable {V : Type*} [AddCommGroup V] [Module ℚ V] (D : V →+ V)

def iter (a : V) : ℕ → V
  | 0 => a
  | n+1 => ((n:ℚ)+1)⁻¹ • D (iter a n)

theorem step (a : V) (n : ℕ) : D (iter D a n) = (n+1) • iter D a (n+1) := by
  have h : (n:ℚ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [iter,← Nat.cast_smul_eq_nsmul ℚ,Nat.cast_add,Nat.cast_one,
    smul_smul,mul_inv_cancel₀ h,one_smul]

theorem iter_add (a b : V) (n : ℕ) :
    iter D (a+b) n = iter D a n + iter D b n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iter,ih,map_add,smul_add]

theorem iter_unique (a : V) (f : ℕ → V) (h0 : f 0 = a)
    (h : ∀ n, D (f n) = (n+1) • f (n+1)) (n : ℕ) : iter D a n = f n := by
  induction n with
  | zero => exact h0.symm
  | succ n ih =>
    apply Translation.cancel (n := n)
    rw [← step,← h,ih]
end

variable {k B : Type*} [CommRing k] [CommRing B] [Algebra k B] [Algebra ℚ B]
variable (δ : Derivation k B B)

def coeff (n : ℕ) (a : B) := iter δ.toLinearMap.toAddMonoidHom a n

theorem coeff_step (n : ℕ) (a : B) :
    δ (coeff δ n a) = (n+1) • coeff δ (n+1) a :=
  step δ.toLinearMap.toAddMonoidHom a n

theorem coeff_mul (a b : B) (n : ℕ) :
    (∑ p ∈ antidiagonal n, coeff δ p.1 a * coeff δ p.2 b) = coeff δ n (a*b) := by
  refine Translation.convolution δ.toLinearMap.toAddMonoidHom
    (fun i j => coeff δ i a * coeff δ j b) (fun i => coeff δ i (a*b)) ?_ rfl
    (fun i => coeff_step δ i _) n
  intro i j
  change δ _ = _
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,coeff_step,coeff_step,
    mul_comm (coeff δ j b),smul_mul_assoc,mul_smul_comm,add_comm]

variable {m : Type*} [Fintype m] [DecidableEq m]
local notation "M" => Matrix m m B

def along (U : M) : M →+ M where
  toFun V := V.map δ + U * V
  map_zero' := by
    have e : (0:M).map δ = 0 := Matrix.ext fun _ _ => map_zero δ
    rw [e,mul_zero,add_zero]
  map_add' V W := by
    have e : (V+W).map δ = V.map δ + W.map δ :=
      Matrix.ext fun _ _ => map_add δ _ _
    rw [e,mul_add,add_add_add_comm]

omit [DecidableEq m] [Algebra ℚ B] in
theorem product (U V W : M) :
    along δ U (V*W) = along δ U V * W + V * W.map δ := by
  have h : (V*W).map δ = V.map δ * W + V * W.map δ := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply,Matrix.mul_apply,Matrix.add_apply,map_sum,
      Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun _ _ => mul_comm _ _
  change (V * W).map δ + U * (V * W) = (V.map δ + U * V) * W + V * W.map δ
  rw [h,add_mul,mul_assoc,add_right_comm]

def terms (U : M) := iter (along δ U) 1

theorem first (U : M) : terms δ U 1 = U := by
  have h : (1:M).map δ = 0 := by
    apply Matrix.ext
    intro i j
    by_cases e : i = j <;> simp [Matrix.one_apply,e]
  have e : along δ U 1 = U := by
    change (1:M).map δ + U * 1 = U
    rw [h,mul_one,zero_add]
  simp [terms,iter,e]

theorem ordered (U : M) (i j : ℕ) :
    (∑ p ∈ antidiagonal i, terms δ U p.1 * (terms δ U j).map (coeff δ p.2)) =
    (i+j).choose i • terms δ U (i+j) := by
  refine Translation.convolution (along δ U)
    (fun a b => terms δ U a * (terms δ U j).map (coeff δ b))
    (fun n => (n+j).choose n • terms δ U (n+j)) ?_ ?_
    (fun n => Translation.translated_step _ _ (step (along δ U) 1) n j) i
  · intro a b
    have e : ((terms δ U j).map (coeff δ b)).map δ =
        (b+1) • (terms δ U j).map (coeff δ (b+1)) := Matrix.ext fun _ _ => coeff_step δ b _
    have t : along δ U (terms δ U a) = (a+1) • terms δ U (a+1) := step _ _ _
    rw [product,e,t,smul_mul_assoc,mul_smul_comm]
  · have h : (terms δ U j).map (coeff δ 0) = terms δ U j := Matrix.ext fun _ _ => rfl
    simp only [zero_add,Nat.choose_zero_right,one_smul,h,show terms δ U 0 = 1 from rfl,one_mul]

end
end GLCJet.OneVariable
