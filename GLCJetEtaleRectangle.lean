import GLCJetEtaleTaylor
import GLCJetTranslationFaces
import GLCEtaleDerivationsCommute
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Two commuting directions. Moving the evaluation point of the second
transport is essential even when the curvature is zero. -/
namespace GLCJet.Rectangle
open OneVariable Translation Finset EtaleTensor
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 1300

section
variable {W : Type*} [AddCommGroup W] [Module ℚ W] {D E : W →+ W}

theorem divided_commute (h : Function.Commute D E) (w : W) (i j : ℕ) :
    iter D (iter E w j) i = iter E (iter D w i) j := by
  have aux (v : W) : D (iter E v j) = iter E (D v) j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iter,iter,map_rat_smul,h _,ih]
  have linear (q : ℚ) (v : W) : iter E (q • v) j = q • iter E v j := by
    clear aux
    induction j with
    | zero => rfl
    | succ j ih => rw [iter,iter,ih,map_rat_smul,smul_comm]
  induction i with
  | zero => rfl
  | succ i ih => rw [iter,iter,ih,aux,linear]
end

variable {k B R : Type} [CommRing k] [CommRing B] [Algebra k B] [CommRing R]
variable {m : Type*} [Fintype m] [DecidableEq m]
local notation "M" => Matrix m m B
variable (d e : Derivation k B B) (U V : Matrix m m B)

/-- The coordinate curvature coefficient in the order dx ∧ dy. -/
def mixed : M := (V.map d + U * V) - (U.map e + V * U)

omit [DecidableEq m] in
theorem commutator (h : Function.Commute d e) (W : M) :
    along d U (along e V W) - along e V (along d U W) = mixed d e U V * W := by
  have H : (W.map e).map d = (W.map d).map e := Matrix.ext fun _ _ => h _
  change along d U (W.map e + V * W) - along e V (W.map d + U * W) = _
  rw [map_add,map_add,product,product,mixed,sub_mul]
  change ((W.map e).map d + U * W.map e + ((V.map d + U * V) * W + V * W.map d)) -
    ((W.map d).map e + V * W.map d + ((U.map e + V * U) * W + U * W.map e)) = _
  rw [H]
  abel

theorem mixed_zero_iff (h : Function.Commute d e) :
    mixed d e U V = 0 ↔ Function.Commute (along d U) (along e V) := by
  constructor
  · intro hz W
    apply sub_eq_zero.mp
    rw [commutator d e U V h,hz,zero_mul]
  · intro hc
    simpa only [mul_one] using (commutator d e U V h 1).symm.trans (sub_eq_zero.mpr (hc 1))

variable [Algebra ℚ B]

/-- Translate an arbitrary matrix, including a coefficient of a different direction. -/
theorem convolution_apply (W : M) (i : ℕ) :
    (∑ p ∈ antidiagonal i, terms d U p.1 * W.map (coeff d p.2)) =
      iter (along d U) W i := by
  refine Translation.convolution (along d U)
    (fun a b => terms d U a * W.map (coeff d b))
    (iter (along d U) W) ?_ ?_ (step _ _) i
  · intro a b
    have H : (W.map (coeff d b)).map d =
        (b+1) • W.map (coeff d (b+1)) := Matrix.ext fun _ _ => coeff_step d b _
    have K : along d U (terms d U a) = (a+1) • terms d U (a+1) := step _ _ _
    rw [product,H,K,smul_mul_assoc,mul_smul_comm]
  · have H : W.map (coeff d 0) = W := Matrix.ext fun _ _ => rfl
    simp only [H,show terms d U 0 = 1 from rfl,one_mul]
    rfl

theorem move (W : M) (f : B →+* R) (n : ℕ) {s : R} (hs : s^(n+1) = 0) :
    sumAt (terms d U) n f s * (taylorHom d f n s hs).mapMatrix W =
      sumAt (iter (along d U) W) n f s := by
  have H : (taylorHom d f n s hs).mapMatrix W =
      series n s (fun i => f.mapMatrix (W.map (coeff d i))) := by
    apply Matrix.ext
    intro r c
    rw [series,Matrix.sum_apply]
    simp only [Matrix.smul_apply,smul_eq_mul,RingHom.mapMatrix_apply,Matrix.map_apply]
    rfl
  rw [H,sumAt,sumAt]
  apply ordered_eval n hs
  intro i
  simpa only [map_sum,map_mul] using congrArg f.mapMatrix (convolution_apply d U W i)

/-- The two routes reach the same endpoint. The two step parameters are
independently nilpotent and may have different truncation orders. -/
theorem endpoint_square (h : Function.Commute d e) (f : B →+* R)
    (n r : ℕ) {s t : R} (hs : s^(n+1) = 0) (ht : t^(r+1) = 0) :
    taylorHom e (taylorHom d f n s hs) r t ht =
    taylorHom d (taylorHom e f r t ht) n s hs := by
  ext a
  change expansion e (taylorHom d f n s hs) r t a = expansion d (taylorHom e f r t ht) n s a
  simp only [expansion,series,taylorHom,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,
    smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have eij : coeff d i (coeff e j a) = coeff e j (coeff d i a) :=
    divided_commute (D := d.toLinearMap.toAddMonoidHom) (E := e.toLinearMap.toAddMonoidHom)
      h a i j
  rw [eij,smul_comm]

/-- Ordered matrix products with the second leg based at the moved point. -/
theorem transport_square (h : Function.Commute d e) (flat : mixed d e U V = 0)
    (f : B →+* R) (n r : ℕ) {s t : R} (hs : s^(n+1) = 0) (ht : t^(r+1) = 0) :
    sumAt (terms d U) n f s * sumAt (terms e V) r (taylorHom d f n s hs) t =
    sumAt (terms e V) r f t * sumAt (terms d U) n (taylorHom e f r t ht) s := by
  change _ * (∑ j ∈ range (r+1), t^j • (taylorHom d f n s hs).mapMatrix (terms e V j)) =
    _ * (∑ i ∈ range (n+1), s^i • (taylorHom e f r t ht).mapMatrix (terms d U i))
  simp only [mul_sum,mul_smul_comm,move]
  simp only [sumAt,series,smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have eij : iter (along d U) (terms e V j) i = iter (along e V) (terms d U i) j :=
    divided_commute ((mixed_zero_iff d e U V h).mp flat) 1 i j
  rw [eij,smul_comm]

section Chart
variable (k B)
local notation "P" => MvPolynomial (Fin 2) k
variable [Algebra (MvPolynomial (Fin 2) k) B] [IsScalarTower k (MvPolynomial (Fin 2) k) B]
variable [Algebra.FormallyEtale (MvPolynomial (Fin 2) k) B]

def axis (i : Fin 2) : Derivation k B B :=
  extendBaseDerivation (MvPolynomial.pderiv i : Derivation k P P)

omit [Algebra ℚ B] in
theorem axis_commute : Function.Commute (axis k B 0) (axis k B 1) := by
  apply extendBaseDerivations_commute
  have H : derivationDifference (MvPolynomial.pderiv 0 : Derivation k P P)
      (MvPolynomial.pderiv 1) = 0 := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [derivationDifference_apply,MvPolynomial.pderiv_X,MvPolynomial.pderiv_X]
    simp only [Pi.single_apply]
    split_ifs <;> simp
  intro b
  apply sub_eq_zero.mp
  exact DFunLike.congr_fun H b

def coordinate (i : Fin 2) : B := algebraMap P B (MvPolynomial.X i)

omit [Algebra ℚ B] in
theorem axis_coordinate (i j : Fin 2) :
    axis k B i (coordinate k B j) = if j = i then 1 else 0 := by
  simp only [axis,coordinate,extendBaseDerivation_apply,MvPolynomial.pderiv_X,Pi.single_apply]
  split <;> simp

/-- Identify an independently supplied step that only changes coordinate i. -/
theorem axis_endpoint (i : Fin 2) (I : Ideal R) (n : ℕ) (hi : I^(n+1) = ⊥)
    (f g : B →+* R) (base : ∀ r, f (algebraMap k B r) = g (algebraMap k B r))
    (close : ∀ b, g b - f b ∈ I)
    (fixed : ∀ j, j ≠ i → f (coordinate k B j) = g (coordinate k B j)) :
    g = taylorHom (axis k B i) f n (g (coordinate k B i) - f (coordinate k B i))
      (Ideal.mem_bot.mp (hi ▸ Ideal.pow_mem_pow (close _) (n+1))) := by
  let s := g (coordinate k B i) - f (coordinate k B i)
  have hs : s^(n+1) = 0 := Ideal.mem_bot.mp (hi ▸ Ideal.pow_mem_pow (close _) (n+1))
  let F := taylorHom (axis k B i) f n s hs
  have eq : g.comp (algebraMap P B) = F.comp (algebraMap P B) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change g (algebraMap P B (algebraMap k P r)) = F (algebraMap P B (algebraMap k P r))
      rw [← IsScalarTower.algebraMap_apply k P B]
      exact (base r).symm.trans (constant _ f n s (Derivation.map_algebraMap (axis k B i) r)).symm
    · intro j
      change g (coordinate k B j) = expansion (axis k B i) f n s (coordinate k B j)
      by_cases h : j = i
      · subst j
        rw [expansion_coord _ f n s hs (by simp [axis_coordinate])]
        unfold s
        abel
      · rw [constant _ f n s (by simp [axis_coordinate,h]),fixed j h]
  letI : Algebra P R := (F.comp (algebraMap P B)).toAlgebra
  let G : B →ₐ[P] R := { g with commutes' := fun r => RingHom.congr_fun eq r }
  let T : B →ₐ[P] R := { F with commutes' := fun _ => rfl }
  have h : G = T := Algebra.FormallyUnramified.ext I ⟨n+1,hi⟩ fun b =>
    (Ideal.Quotient.eq.mpr (close b)).trans (expansion_mod (axis k B i) I f n (close _) b).symm
  exact congrArg AlgHom.toRingHom h

local notation "dx" => axis k B 0
local notation "dy" => axis k B 1

/-- The genuine chart comparison. Each second leg uses its supplied intermediate
point, with only congruence, base and transverse-coordinate conditions. -/
theorem chart_square [Algebra k R] (A C : Matrix m m B) (flat : mixed dx dy A C = 0)
    (I J : Ideal R) (n r : ℕ) (hi : I^(n+1) = ⊥) (hj : J^(r+1) = ⊥)
    (f g h : B →ₐ[k] R)
    (gx : ∀ b, g b - f b ∈ I) (hy : ∀ b, h b - f b ∈ J)
    (gy : f (coordinate k B 1) = g (coordinate k B 1))
    (hx : f (coordinate k B 0) = h (coordinate k B 0)) :
    let s := g (coordinate k B 0) - f (coordinate k B 0)
    let t := h (coordinate k B 1) - f (coordinate k B 1)
    sumAt (terms dx A) n f.toRingHom s * sumAt (terms dy C) r g.toRingHom t =
    sumAt (terms dy C) r f.toRingHom t * sumAt (terms dx A) n h.toRingHom s := by
  have G := axis_endpoint k B 0 I n hi f.toRingHom g.toRingHom
    (fun a => (f.commutes a).trans (g.commutes a).symm) gx
    (fun j H => by rw [show j = 1 by omega];exact gy)
  have H := axis_endpoint k B 1 J r hj f.toRingHom h.toRingHom
    (fun a => (f.commutes a).trans (h.commutes a).symm) hy
    (fun j H => by rw [show j = 0 by omega];exact hx)
  dsimp only
  rw [G,H]
  exact transport_square dx dy A C (axis_commute k B) flat _ _ _ _ _

end Chart
end
end GLCJet.Rectangle
