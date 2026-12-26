import GLCJetWeylAction

/-! Evaluate divided Weyl powers on arbitrary polynomial sections inside
the actual finite two-point quotients. -/
namespace GLCJet.PolynomialLine.Action
open OneVariable Translation Finset
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 1500
set_option maxRecDepth 3000
attribute [local instance] instFormallyEtaleB
local notation "δ" => direction ℚ B
local notation "L" => LocalChart.left ℚ B
local notation "P" => LocalChart.right ℚ B

def potential (a : B) : Matrix Unit Unit B := fun _ _ => a

theorem frame_steps (a : B) (n : ℕ) :
    terms δ (potential a) n () () = value a 1 n := by
  let f (i : ℕ) := terms δ (potential a) i () ()
  have h (i : ℕ) : op a (f i) = (i+1) • f (i+1) := by
    have h₀ := step (along δ (potential a)) (1 : Matrix Unit Unit B) i
    have h₁ := congrArg (fun M => M () ()) h₀
    change δ (f i) + (potential a * terms δ (potential a) i) () () = (i+1) • f (i+1) at h₁
    rw [Matrix.mul_apply,Fintype.sum_unique] at h₁
    rw [op_apply,← direction_eq]
    exact h₁
  exact (iter_unique (op a).toAddMonoidHom 1 f (Matrix.one_apply_eq _) h n).symm.trans
    (iter_unique (op a).toAddMonoidHom 1 (value a 1) (value_zero a 1) (value_step a 1) n)

def jump (n : ℕ) := P n x - L n x

theorem jump_nil (n : ℕ) : (jump n)^(n+1) = 0 := by
  let I := KaehlerDifferential.ideal ℚ B
  change (Ideal.Quotient.mk (I^(n+1)) (LocalChart.upper ℚ B x) -
    Ideal.Quotient.mk (I^(n+1)) (LocalChart.lower ℚ B x))^(n+1) = 0
  rw [← map_sub,← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_mem_pow (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal ℚ x) (n+1))

theorem source (f : B) (n : ℕ) :
    P n f = series n (jump n) (fun i => L n (coeff δ i f)) := by
  let I := KaehlerDifferential.ideal ℚ B
  let π := Ideal.Quotient.mk (I^(n+1))
  have hi : (Ideal.map π I)^(n+1) = ⊥ := by
    rw [← Ideal.map_pow,Ideal.map_quotient_self]
  apply endpoint ℚ B (Ideal.map π I) n hi (L n).toRingHom (P n).toRingHom
  · intro r
    exact ((L n).commutes r).trans ((P n).commutes r).symm
  · intro b
    have h := Ideal.mem_map_of_mem π
      (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal ℚ b)
    rw [map_sub] at h
    exact h

theorem frame_eval (a : B) (n : ℕ) :
    transport ℚ B (potential a) n () () =
      series n (jump n) (fun i => L n (value a 1 i)) := by
  unfold transport Translation.pair sumAt series
  rw [Matrix.sum_apply]
  apply sum_congr rfl
  intro i _
  change jump n ^ i * L n (terms δ (potential a) i () ()) = _
  rw [frame_steps]
  rfl

/-- At every finite order send the source section across the actual
transport matrix. Its target expansion uses the Weyl action on f. -/
theorem section_transport (a f : B) (n : ℕ) :
    P n f * transport ℚ B (potential a) n () () =
      series n (jump n) (fun i => L n (rep a (divided i) f)) := by
  rw [mul_comm (P n f),frame_eval,source]
  apply ordered_eval n (jump_nil n)
  intro i
  simpa only [map_sum,map_mul] using congrArg (L n) (value_product a f i)

theorem cut_two (f : B) :
    P 2 f * T = L 2 f + e * L 2 (op x f) + e^2 * L 2 ((2:ℚ)⁻¹ • op x (op x f)) := by
  change P 2 f * transport ℚ B (potential x) 2 () () = _
  rw [section_transport,series,sum_range_succ,sum_range_succ,sum_range_one]
  change e^0 * L 2 (value x f 0) + e^1 * L 2 (value x f 1) +
    e^2 * L 2 (value x f 2) = _
  rw [pow_zero,one_mul,pow_one,value_zero,value_pow,value_pow]
  norm_num [Nat.factorial,pow_two,Module.End.mul_apply]
end
end GLCJet.PolynomialLine.Action
