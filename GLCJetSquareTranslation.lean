import GLCJetFiniteTranslation
import GLCJetSquareRecurrence

/-! Finite Taylor evaluation is the second endpoint, by the actual square-chart root lift. -/
namespace GLCJet.SquareChart.Direction
open Translation Finset
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1200

theorem coef_const {b : B} (h : partialX b = 0) (n : ℕ) : coef (n+1) b = 0 := by
  induction n with
  | zero => simp [coef,h]
  | succ n ih => rw [coef]; simp only [ih,map_zero,mul_zero]

theorem coef_x : coef 1 (chart x) = 1 := by simp [coef,partialX_x]

theorem coef_high (n : ℕ) : coef (n+1+1) (chart x) = 0 := by
  induction n with
  | zero => rw [coef];simp only [coef_x,Derivation.map_one_eq_zero,mul_zero]
  | succ n ih => rw [coef];simp only [ih,map_zero,mul_zero]

variable {R : Type} [CommRing R]

def expansion (f : B →+* R) (n : ℕ) (s : R) (a : B) :=
  series n s (fun i => f (coef i a))

theorem constant (f : B →+* R) (n : ℕ) (s : R) {b : B} (h : partialX b = 0) :
    expansion f n s b = f b := by
  rw [expansion,series,sum_range_succ']
  simp only [coef_const h,map_zero,smul_zero,sum_const_zero,zero_add,pow_zero,one_smul]
  rfl

def taylorHom (f : B →+* R) (n : ℕ) (s : R) (hs : s^(n+1) = 0) : B →+* R where
  toFun := expansion f n s
  map_zero' := (constant f n s (map_zero partialX)).trans (map_zero f)
  map_one' := (constant f n s (Derivation.map_one_eq_zero partialX)).trans (map_one f)
  map_add' a b := by simp only [expansion,series,coef_add,map_add,smul_add,sum_add_distrib]
  map_mul' a b := by
    symm
    apply ordered_eval n hs
    intro i
    have h := congrArg f (coef_mul a b i)
    simpa only [map_sum,map_mul] using h

theorem expansion_x (f : B →+* R) (n : ℕ) (s : R) (hs : s^(n+1) = 0) :
    expansion f n s (chart x) = f (chart x) + s := by
  cases n with
  | zero =>
    rw [pow_one] at hs
    simp [expansion,series,coef,hs]
  | succ n =>
    rw [expansion,series,sum_range_succ',sum_range_succ']
    simp only [coef_high,coef_x,map_zero,smul_zero,sum_const_zero,zero_add,pow_zero,
      one_smul,pow_one,map_one,smul_eq_mul,mul_one]
    simp [coef,add_comm]

theorem expansion_mod (I : Ideal R) (f : B →+* R) (n : ℕ) {s : R} (hs : s ∈ I) (a : B) :
    Ideal.Quotient.mk I (expansion f n s a) = Ideal.Quotient.mk I (f a) := by
  rw [expansion,series,sum_range_succ']
  simp only [smul_eq_mul,map_add,map_sum,map_mul,map_pow,Ideal.Quotient.eq_zero_iff_mem.mpr hs,
    pow_succ,mul_zero,zero_mul,sum_const_zero,zero_add,pow_zero,one_mul]
  rfl

/-- Finite Taylor identity for any two ring maps agreeing on u modulo the nilpotent ideal. -/
theorem endpoint_all (I : Ideal R) (n : ℕ) (hi : I^(n+1) = ⊥) (f g : B →+* R)
    (hu : g u - f u ∈ I) (a : B) :
    g a = expansion f n (g (chart x) - f (chart x)) a := by
  let s := g (chart x) - f (chart x)
  have eu : Ideal.Quotient.mk I (g u) = Ideal.Quotient.mk I (f u) :=
    Ideal.Quotient.eq.mpr hu
  have hs : s ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [show s = g (chart x) - f (chart x) from rfl, chart_x,map_sub,map_pow,map_pow,map_pow,map_pow,eu,sub_self]
  have z : s^(n+1) = 0 := Ideal.mem_bot.mp (hi ▸ Ideal.pow_mem_pow hs (n+1))
  let F := taylorHom f n s z
  have eq : g = F := by
    apply hom_ext
    apply root_unique (I := I) ⟨n+1,hi⟩
    · exact (two_unit (g.comp (algebraMap ℚ B))).mul (u_unit.map g)
    · rw [← map_pow,← map_pow,← chart_x]
      change g (chart x) = expansion f n s (chart x)
      rw [expansion_x f n s z,show s = g (chart x) - f (chart x) from rfl]
      abel
    · exact eu.trans (expansion_mod I f n hs u).symm
  exact RingHom.congr_fun eq a

end
end GLCJet.SquareChart.Direction
