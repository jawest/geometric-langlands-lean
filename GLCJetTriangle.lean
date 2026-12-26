import GLCJetEtaleRectangle

/-! From the rectangular product with a moving midpoint to total-degree truncation. -/
namespace GLCJet.Triangle
open OneVariable Rectangle Translation Finset
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 1200
variable {k B R S : Type} [CommRing k] [CommRing B] [Algebra k B] [Algebra ℚ B]
variable [CommRing R] [CommRing S]
variable {m : Type*} [Fintype m] [DecidableEq m]
variable (d e : Derivation k B B) (U V : Matrix m m B)

def term (i j : ℕ) := iter (along d U) (terms e V j) i

def eval (n : ℕ) (f : B →+* R) (s t : R) :=
  ∑ l ∈ range (n+1), ∑ p ∈ antidiagonal l,
    (t^p.1*s^p.2) • f.mapMatrix (term d e U V p.2 p.1)

theorem nil {I : Ideal R} {n : ℕ} (hi : I^(n+1) = ⊥) {s : R} (hs : s ∈ I) :
    s^(n+1) = 0 := Ideal.mem_bot.mp (hi ▸ Ideal.pow_mem_pow hs (n+1))

theorem factor (I : Ideal R) (n : ℕ) (hi : I^(n+1) = ⊥) (f : B →+* R)
    {s t : R} (hs : s ∈ I) (ht : t ∈ I) :
    eval d e U V n f s t = sumAt (terms d U) n f s *
      sumAt (terms e V) n (taylorHom d f n s (nil hi hs)) t := by
  change _ = _ * (∑ j ∈ range (n+1), t^j • (taylorHom d f n s (nil hi hs)).mapMatrix (terms e V j))
  simp only [mul_sum,Matrix.mul_smul,Rectangle.move]
  simp only [sumAt,series,smul_sum,smul_smul]
  symm
  exact collect n (fun j i => (t^j*s^i) • f.mapMatrix (term d e U V i j))
    (fun j i h => by simp only [truncate I n hi ht hs j i h,zero_smul])

theorem map_eval (n : ℕ) (f : B →+* R) (s t : R) (g : R →+* S) :
    g.mapMatrix (eval d e U V n f s t) = eval d e U V n (g.comp f) (g s) (g t) := by
  simp only [eval,map_sum]
  refine sum_congr rfl fun l _ => sum_congr rfl fun p _ => Matrix.ext fun i j => ?_
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,
    map_mul,map_pow,RingHom.comp_apply]

theorem shorten (I : Ideal R) {r n : ℕ} (hr : I^(r+1) = ⊥) (h : r ≤ n) (f : B →+* R)
    {s t : R} (hs : s ∈ I) (ht : t ∈ I) :
    eval d e U V n f s t = eval d e U V r f s t := by
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ h))
  intro i _ hi
  apply sum_eq_zero
  intro p hp
  have eq := mem_antidiagonal.mp hp
  rw [truncate I r hr ht hs p.1 p.2 (by rw [eq]; exact Nat.le_of_not_gt (mt mem_range.mpr hi)),
    zero_smul]

theorem one_axis (I : Ideal R) (n : ℕ) (hi : I^(n+1) = ⊥) (f : B →+* R)
    {s t : R} (hs : s ∈ I) (ht : t ∈ I) :
    sumAt (terms d U) n f s * sumAt (terms d U) n (taylorHom d f n s (nil hi hs)) t =
      sumAt (terms d U) n f (s+t) := by
  have H (j i : ℕ) : iter (along d U) (terms d U j) i = (i+j).choose i • terms d U (i+j) :=
    (convolution_apply d U _ i).symm.trans (ordered d U i j)
  change _ * (∑ j ∈ range (n+1), t^j • (taylorHom d f n s (nil hi hs)).mapMatrix (terms d U j)) = _
  rw [mul_sum]
  refine Eq.trans ?_ (binomial I n hi hs ht (fun r => f.mapMatrix (terms d U r)))
  rw [sum_comm (f := fun i j => (s^i*t^j) • ((i+j).choose i • f.mapMatrix (terms d U (i+j))))]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul,Rectangle.move,sumAt,series,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [H,map_nsmul,smul_smul,mul_comm (t^j)]

end
end GLCJet.Triangle
