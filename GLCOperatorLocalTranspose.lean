import GLCOperatorSheaf

/-!
# Local transpose on the affine operator filtration

Transpose acts on a normal form by moving each coefficient to the right
and negating the derivative. It is k-linear, reverses composition, and
commutes with affine restriction and enlargement of the order bound.
-/

namespace GLCPrincipal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

variable (k R : Type u) [Field k] [CommRing R] [Algebra k R]
  [Algebra (Polynomial k) R] [IsScalarTower k (Polynomial k) R]
  (g : Polynomial k) [IsLocalization.Away g R] [CharZero k]

local notation "D" => Derivation.toLinearMap (deriv k R g)

/-- Truncated formula, used only for inputs with the indicated order bound. -/
def reverseAt (n : ℕ) : Op k R →ₗ[k] Op k R where
  toFun F := ∑ j : Fin (n+1), (-D)^j.val * mult k R (coeff k R F j.val)
  map_add' F G := by simp only [coeff, map_add, smul_add, mul_add, Finset.sum_add_distrib]
  map_smul' c F := by
    simp only [RingHom.id_apply, coeff, map_smul, smul_comm _ c, mul_smul_comm,
      Finset.smul_sum]

theorem reverseAt_term {n j : ℕ} (hj : j ≤ n) (a : R) :
    reverseAt k R g n (term k R g j a) = (-D)^j * mult k R a := by
  change ∑ i : Fin (n+1), (-D)^i.val * mult k R (coeff k R (term k R g j a) i.val) = _
  rw [Finset.sum_eq_single (⟨j,Nat.lt_succ_of_le hj⟩ : Fin (n+1))]
  · have hn : (j.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    dsimp only [coeff]
    rw [moment_term, if_pos rfl, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ hn, one_smul]
  · intro i _ h
    have he : i.val ≠ j := fun e => h (Fin.ext e)
    rw [coeff, moment_term, if_neg he, smul_zero, map_zero, mul_zero]
  · simp

theorem reverseAt_order {n : ℕ} {F : Op k R} (h : F ∈ orderLe k R n) :
    reverseAt k R g n F ∈ orderLe k R n := by
  rw [order_eq_ordered k R g, ordered] at h
  induction h using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨j,hj,a,rfl⟩ := hx
    rw [reverseAt_term k R g hj]
    apply order_mono k R hj
    clear hj
    induction j with
    | zero => rw [pow_zero, one_mul]; exact mult_order_zero k R a
    | succ j ih =>
      rw [pow_succ', mul_assoc, add_comm]
      exact order_mul k R ((orderLe k R 1).neg_mem (order_deriv k R g)) ih

theorem reverseAt_raise {i j : ℕ} (hij : i ≤ j) {F : Op k R} (h : F ∈ orderLe k R i) :
    reverseAt k R g j F = reverseAt k R g i F := by
  rw [order_eq_ordered k R g, ordered] at h
  induction h using Submodule.span_induction with
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, hx]
  | mem x hx =>
    obtain ⟨l,hl,a,rfl⟩ := hx
    rw [reverseAt_term k R g (hl.trans hij), reverseAt_term k R g hl]

theorem reverseAt_mult (a : R) {n : ℕ} {F : Op k R} (h : F ∈ orderLe k R n) :
    reverseAt k R g n (mult k R a * F) = reverseAt k R g n F * mult k R a := by
  rw [order_eq_ordered k R g, ordered] at h
  induction h using Submodule.span_induction with
  | zero => rw [mul_zero, map_zero, zero_mul]
  | add x y _ _ hx hy => rw [mul_add, map_add, hx, hy, map_add, add_mul]
  | smul c x _ hx => rw [mul_smul_comm, map_smul, hx, map_smul, smul_mul_assoc]
  | mem x hx =>
    obtain ⟨j,hj,b,rfl⟩ := hx
    have he : mult k R a * term k R g j b = term k R g j (b*a) := by
      rw [term, term, mul_comm b a, map_mul, mul_assoc]
    rw [he, reverseAt_term k R g hj, reverseAt_term k R g hj, map_mul, mul_assoc]

omit [Algebra (Polynomial k) R] [IsScalarTower k (Polynomial k) R] [CharZero k] in
private theorem neg_comp (A B : Op k R) : (-A) * B = -(A * B) := rfl

omit [Algebra (Polynomial k) R] [IsScalarTower k (Polynomial k) R] [CharZero k] in
private theorem comp_neg (A B : Op k R) : A * (-B) = -(A * B) := by
  refine LinearMap.ext fun x => ?_
  rw [Module.End.mul_apply, LinearMap.neg_apply, map_neg]
  rfl

theorem reverseAt_deriv {n : ℕ} {F : Op k R} (h : F ∈ orderLe k R n) :
    reverseAt k R g (n+1) (D * F) = reverseAt k R g n F * (-D) := by
  rw [order_eq_ordered k R g, ordered] at h
  induction h using Submodule.span_induction with
  | zero => rw [mul_zero, map_zero, map_zero, zero_mul]
  | add x y _ _ hx hy => rw [mul_add, map_add, hx, hy, map_add, add_mul]
  | smul c x _ hx => rw [mul_smul_comm, map_smul, hx, map_smul, smul_mul_assoc]
  | mem x hx =>
    obtain ⟨j,hj,b,rfl⟩ := hx
    have hb := comm_deriv k R g b
    rw [comm_apply] at hb
    have he : D * term k R g j b = term k R g j (deriv k R g b) + term k R g (j+1) b := by
      rw [term, term, term, ← mul_assoc, sub_eq_iff_eq_add.mp hb, add_mul, pow_succ', mul_assoc]
    rw [he, map_add, reverseAt_term k R g (Nat.le.step hj),
      reverseAt_term k R g (Nat.succ_le_succ hj), reverseAt_term k R g hj,
      ← hb, pow_succ, mul_assoc, ← mul_add, mul_assoc]
    have aux (d m : Op k R) : d*m-m*d + (-d)*m = m*(-d) := by
      rw [neg_comp, comp_neg]; abel
    exact congrArg ((-D)^j * ·) (aux D (mult k R b))

theorem reverseAt_mul {i j : ℕ} {F G : Op k R} (hf : F ∈ orderLe k R i)
    (hg : G ∈ orderLe k R j) :
    reverseAt k R g (i+j) (F * G) = reverseAt k R g j G * reverseAt k R g i F := by
  rw [order_eq_ordered k R g, ordered] at hf
  induction hf using Submodule.span_induction with
  | zero => rw [zero_mul, map_zero, map_zero, mul_zero]
  | add x y _ _ hx hy => rw [add_mul, map_add, hx, hy, map_add, mul_add]
  | smul c x _ hx => rw [smul_mul_assoc, map_smul, hx, map_smul, mul_smul_comm]
  | mem x hx =>
    obtain ⟨l,hl,a,rfl⟩ := hx
    have aux (m : ℕ) : D^m * G ∈ orderLe k R (m+j) ∧
        reverseAt k R g (m+j) (D^m * G) = reverseAt k R g j G * (-D)^m := by
      induction m with
      | zero => rw [pow_zero, pow_zero, one_mul, mul_one, zero_add]; exact ⟨hg,rfl⟩
      | succ m ih =>
        rw [pow_succ', mul_assoc, pow_succ (-D), ← mul_assoc (reverseAt k R g j G),
          Nat.succ_add, reverseAt_deriv k R g ih.1, ih.2]
        exact ⟨by rw [show (m+j).succ = 1+(m+j) by omega]; exact order_mul k R (order_deriv k R g) ih.1,rfl⟩
    rw [reverseAt_term k R g hl, term, mul_assoc,
      reverseAt_mult k R g a (order_mono k R (Nat.add_le_add_right hl j) (aux l).1),
      reverseAt_raise k R g (Nat.add_le_add_right hl j) (aux l).1, (aux l).2, mul_assoc]

theorem reverseAt_twice {n : ℕ} {F : Op k R} (h : F ∈ orderLe k R n) :
    reverseAt k R g n (reverseAt k R g n F) = F := by
  rw [order_eq_ordered k R g, ordered] at h
  induction h using Submodule.span_induction with
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, hx]
  | mem x hx =>
    obtain ⟨j,hj,a,rfl⟩ := hx
    rw [reverseAt_raise k R g hj (term_order k R g j a),
      reverseAt_raise k R g hj (reverseAt_order k R g (term_order k R g j a)),
      reverseAt_term k R g le_rfl]
    clear hj
    induction j with
    | zero => rw [pow_zero, one_mul, ← term_zero k R g, reverseAt_term k R g le_rfl,
        pow_zero, one_mul, term_zero]
    | succ j ih =>
      have hb : (-D)^j * mult k R a ∈ orderLe k R j := by
        rw [← reverseAt_term k R g le_rfl]
        exact reverseAt_order k R g (term_order k R g j a)
      rw [pow_succ', mul_assoc, neg_comp, map_neg, reverseAt_deriv k R g hb,
        ih, comp_neg, neg_neg, term, term, pow_succ, mul_assoc]

variable (S : Type u) [CommRing S] [Algebra k S] [Algebra (Polynomial k) S]
  [IsScalarTower k (Polynomial k) S] (h : Polynomial k) [IsLocalization.Away h S]
  (f : R →ₐ[Polynomial k] S)

theorem reverseAt_map (n : ℕ) (F : orderLe k R n) (x : R) :
    reverseAt k S h n (boundMap k R g S h f n F).val (f x) =
      f (reverseAt k R g n F.val x) := by
  have aux (i : ℕ) (p : R) :
      ((-(deriv k S h).toLinearMap)^i * mult k S (f p)) (f x) =
        f (((-D)^i * mult k R p) x) := by
    induction i with
    | zero => rw [pow_zero, pow_zero, one_mul, one_mul, mult_apply, mult_apply, map_mul]
    | succ i ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc, Module.End.mul_apply,
        Module.End.mul_apply _ _ x, ih, LinearMap.neg_apply, LinearMap.neg_apply,
        Derivation.coeFn_coe, Derivation.coeFn_coe, deriv_map k R g S h f, map_neg]
  simp only [reverseAt, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, map_sum,
    coeff_boundMap k R g S h f, aux]

end
end GLCPrincipal

open CategoryTheory GLCPrincipal
namespace GLCOperatorSheaf
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000
variable (k : Type u) [Field k] [CharZero k] (U V : Domain k)

def localTranspose (n : ℕ) : Sections k U n ≃ₗ[k] Sections k U n :=
  let t : orderLe k (Functions k U) n ≃ₗ[k] orderLe k (Functions k U) n := {
    toFun := fun F => ⟨_,reverseAt_order k _ (equation k U) F.property⟩
    invFun := fun F => ⟨_,reverseAt_order k _ (equation k U) F.property⟩
    left_inv := fun F => Subtype.ext (reverseAt_twice k _ (equation k U) F.property)
    right_inv := fun F => Subtype.ext (reverseAt_twice k _ (equation k U) F.property)
    map_add' := fun F G => Subtype.ext (map_add (reverseAt k _ (equation k U) n) F.val G.val)
    map_smul' := fun a F => Subtype.ext (map_smul (reverseAt k _ (equation k U) n) a F.val) }
  (operator k U n).trans (t.trans (operator k U n).symm)

theorem localTranspose_operator {n : ℕ} (s : Sections k U n) :
    (operator k U n (localTranspose k U n s)).val =
      reverseAt k _ (equation k U) n (operator k U n s).val := by
  simp only [localTranspose, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

theorem localTranspose_twice {n : ℕ} (s : Sections k U n) :
    localTranspose k U n (localTranspose k U n s) = s := by
  apply (operator k U n).injective
  apply Subtype.ext
  rw [localTranspose_operator, localTranspose_operator,
    reverseAt_twice k _ _ (operator k U n s).property]

theorem localTranspose_raise {i j : ℕ} (h : i ≤ j) (s : Sections k U i) :
    localTranspose k U j (raise k U h s) = raise k U h (localTranspose k U i s) := by
  apply (operator k U j).injective
  apply Subtype.ext
  rw [localTranspose_operator, operator_raise, operator_raise, localTranspose_operator,
    reverseAt_raise k _ _ h (operator k U i s).property]

theorem localTranspose_compose {i j : ℕ} (s : Sections k U i) (t : Sections k U j) :
    (operator k U (i+j) (localTranspose k U (i+j) (compose k U s t))).val =
      (operator k U (j+i) (compose k U (localTranspose k U j t) (localTranspose k U i s))).val := by
  rw [localTranspose_operator, operator_compose, operator_compose]
  simp only [composeBound, localTranspose_operator]
  exact reverseAt_mul k _ _ (operator k U i s).property (operator k U j t).property

theorem localTranspose_res (f : V ⟶ U) {n : ℕ} (s : Sections k U n) :
    localTranspose k V n (sectionRes k U V f s) =
      sectionRes k U V f (localTranspose k U n s) := by
  apply (operator k V n).injective
  apply Subtype.ext
  suffices ∀ p, (operator k V n (localTranspose k V n (sectionRes k U V f s))).val
      (algebraMap (Polynomial k) (Functions k V) p) =
      (operator k V n (sectionRes k U V f (localTranspose k U n s))).val
      (algebraMap (Polynomial k) (Functions k V) p) from
    congrArg (fun F : finiteOrder k (Functions k V) => F.val) (finite_ext k _ (equation k V)
      (forgetBound k _ (operator k V n (localTranspose k V n (sectionRes k U V f s))))
      (forgetBound k _ (operator k V n (sectionRes k U V f (localTranspose k U n s)))) this)
  intro p
  rw [← (res k U V f).commutes p, operator_res_apply, localTranspose_operator,
    localTranspose_operator, operator_res, reverseAt_map]

end
end GLCOperatorSheaf
