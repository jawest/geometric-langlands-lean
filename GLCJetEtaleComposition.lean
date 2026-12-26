import GLCJetEtaleTaylor
import GLCJetTranslationFaces

/-! Ordered finite transport along a one-variable formally étale chart. -/
namespace GLCJet.OneVariable
open Translation Finset
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 1250

variable (k B : Type) [CommRing k] [CommRing B] [Algebra k B]
variable [Algebra (MvPolynomial (Fin 1) k) B]
variable [IsScalarTower k (MvPolynomial (Fin 1) k) B]
variable [Algebra.FormallyEtale (MvPolynomial (Fin 1) k) B] [Algebra ℚ B]
variable {R : Type} [CommRing R] {m : Type*} [Fintype m] [DecidableEq m]
local notation "M" => Matrix m m B
local notation "x" => coord k B
local notation "d" => direction k B

theorem translated (I : Ideal R) (n : ℕ) (hi : I^(n+1) = ⊥) (f g : B →+* R)
    (base : ∀ r, f (algebraMap k B r) = g (algebraMap k B r))
    (close : ∀ b, g b - f b ∈ I) (U : M) (j : ℕ) :
    sumAt (terms d U) n f (g x - f x) * g.mapMatrix (terms d U j) =
    series n (g x - f x) (fun i => (i+j).choose i • f.mapMatrix (terms d U (i+j))) := by
  have z : (g x - f x)^(n+1) = 0 := Ideal.mem_bot.mp (hi ▸ Ideal.pow_mem_pow (close x) (n+1))
  have H (V : M) : g.mapMatrix V =
      series n (g x - f x) (fun i => f.mapMatrix (V.map (coeff d i))) := by
    apply Matrix.ext
    intro r c
    rw [series,Matrix.sum_apply]
    simp only [Matrix.smul_apply,smul_eq_mul,RingHom.mapMatrix_apply,Matrix.map_apply]
    exact endpoint k B I n hi f g base close (V r c)
  rw [sumAt,H]
  apply ordered_eval n z
  intro i
  simpa only [map_sum,map_mul,map_nsmul] using congrArg f.mapMatrix (ordered d U i j)

theorem compose (I : Ideal R) (n : ℕ) (hi : I^(n+1) = ⊥) (f g : B →+* R)
    (base : ∀ r, f (algebraMap k B r) = g (algebraMap k B r))
    (close : ∀ b, g b - f b ∈ I) (U : M) {t : R} (ht : t ∈ I) :
    sumAt (terms d U) n f (g x - f x) * sumAt (terms d U) n g t =
    sumAt (terms d U) n f (g x - f x + t) := by
  let s := g x - f x
  change sumAt (terms d U) n f s * (∑ j ∈ range (n+1), t^j • g.mapMatrix (terms d U j)) = _
  rw [mul_sum]
  refine Eq.trans ?_ (binomial I n hi (close x) ht (fun r => f.mapMatrix (terms d U r)))
  rw [sum_comm (f := fun i j => (s^i*t^j) • ((i+j).choose i • f.mapMatrix (terms d U (i+j))))]
  apply sum_congr rfl
  intro j _
  rw [Matrix.mul_smul,translated k B I n hi f g base close,series,smul_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_smul,mul_comm (t^j)]

theorem invertible (I : Ideal R) (n : ℕ) (hi : I^(n+1) = ⊥) (f g : B →+* R)
    (base : ∀ r, f (algebraMap k B r) = g (algebraMap k B r))
    (close : ∀ b, g b - f b ∈ I) (U : M) :
    IsUnit (sumAt (terms d U) n f (g x - f x)) := by
  have diag (p : B →+* R) : sumAt (terms d U) n p 0 = 1 := by
    rw [sumAt,series,sum_range_succ']
    simp only [zero_pow (Nat.succ_ne_zero _),zero_smul,sum_const_zero,zero_add,pow_zero,one_smul]
    rw [show terms d U 0 = 1 from rfl,map_one]
  have rev (b : B) : f b - g b ∈ I := by rw [← neg_sub];exact I.neg_mem (close b)
  refine ⟨⟨sumAt (terms d U) n f (g x - f x),sumAt (terms d U) n g (f x - g x),?_,?_⟩,rfl⟩
  · rw [compose k B I n hi f g base close U (rev x),sub_add_sub_cancel,sub_self,diag]
  · rw [compose k B I n hi g f (fun r => (base r).symm) rev U (close x),
      sub_add_sub_cancel,sub_self,diag]

end
end GLCJet.OneVariable
