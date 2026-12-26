import GLCJetSquareTranslation

/-! Actual evaluation in any target with a nilpotent ideal of the indicated order. -/
namespace GLCJet.SquareChart.Direction
open Translation Finset
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1200
variable {R : Type} [CommRing R] {m : Type*} [Fintype m] [DecidableEq m]
local notation "M" => Matrix m m B

def evaluate (f : B →+* R) (n : ℕ) (s : R) (U : M) :=
  series n s (fun i => f.mapMatrix (divided U i))

theorem evaluate_zero (f : B →+* R) (n : ℕ) (U : M) : evaluate f n 0 U = 1 := by
  rw [evaluate,series,sum_range_succ']
  simp only [zero_pow (Nat.succ_ne_zero _),zero_smul,sum_const_zero,zero_add,pow_zero,one_smul]
  rw [divided,map_one]

theorem jump_mem (I : Ideal R) (f g : B →+* R) (hu : g u - f u ∈ I) :
    g (chart x) - f (chart x) ∈ I := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [chart_x,map_sub,map_pow,map_pow,map_pow,map_pow,Ideal.Quotient.eq.mpr hu,sub_self]

theorem matrix_endpoint (I : Ideal R) (n : ℕ) (hi : I^(n+1) = ⊥) (f g : B →+* R)
    (hu : g u - f u ∈ I) (V : M) :
    g.mapMatrix V = series n (g (chart x) - f (chart x))
      (fun i => f.mapMatrix (V.map (coef i))) := by
  apply Matrix.ext
  intro r c
  rw [series,Matrix.sum_apply]
  simp only [Matrix.smul_apply,smul_eq_mul,RingHom.mapMatrix_apply,Matrix.map_apply]
  exact endpoint_all I n hi f g hu (V r c)

/-- Keep the left transport on the left of the moved coefficient. -/
theorem translate_column (I : Ideal R) (n : ℕ) (hi : I^(n+1) = ⊥) (f g : B →+* R)
    (hu : g u - f u ∈ I) (U : M) (j : ℕ) :
    evaluate f n (g (chart x) - f (chart x)) U * g.mapMatrix (divided U j) =
    series n (g (chart x) - f (chart x))
      (fun i => (i+j).choose i • f.mapMatrix (divided U (i+j))) := by
  have z : (g (chart x) - f (chart x))^(n+1) = 0 :=
    Ideal.mem_bot.mp (hi ▸ Ideal.pow_mem_pow (jump_mem I f g hu) (n+1))
  rw [evaluate,matrix_endpoint I n hi f g hu]
  apply ordered_eval n z
  intro i
  have h := congrArg f.mapMatrix (ordered U i j)
  simpa only [map_sum,map_mul,map_nsmul] using h

theorem translated_product (I : Ideal R) (n : ℕ) (hi : I^(n+1) = ⊥) (f g : B →+* R)
    (hu : g u - f u ∈ I) (U : M) {t : R} (ht : t ∈ I) :
    evaluate f n (g (chart x) - f (chart x)) U * evaluate g n t U =
    evaluate f n (g (chart x) - f (chart x) + t) U := by
  let s := g (chart x) - f (chart x)
  change evaluate f n s U * (∑ j ∈ range (n+1), t^j • g.mapMatrix (divided U j)) = _
  rw [mul_sum]
  refine Eq.trans ?_ (binomial I n hi (jump_mem I f g hu) ht
    (fun k => f.mapMatrix (divided U k)))
  rw [sum_comm (f := fun i j => (s^i*t^j) • ((i+j).choose i • f.mapMatrix (divided U (i+j))))]
  apply sum_congr rfl
  intro j _
  rw [Matrix.mul_smul,translate_column I n hi f g hu,series,smul_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_smul,mul_comm (t^j)]

theorem evaluate_unit (I : Ideal R) (n : ℕ) (hi : I^(n+1) = ⊥) (f g : B →+* R)
    (hu : g u - f u ∈ I) (U : M) :
    IsUnit (evaluate f n (g (chart x) - f (chart x)) U) := by
  have hv : f u - g u ∈ I := by rw [← neg_sub]; exact I.neg_mem hu
  refine ⟨⟨evaluate f n (g (chart x) - f (chart x)) U,evaluate g n (f (chart x) - g (chart x)) U,?_,?_⟩,rfl⟩
  · rw [translated_product I n hi f g hu U (jump_mem I g f hv),sub_add_sub_cancel,sub_self,
      evaluate_zero]
  · rw [translated_product I n hi g f hv U (jump_mem I f g hu),sub_add_sub_cancel,sub_self,
      evaluate_zero]

end
end GLCJet.SquareChart.Direction
