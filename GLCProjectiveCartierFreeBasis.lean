import GLCProjectiveCartierGlobalSplit

/-! Monomial bases after restriction of scalars along the coefficient-preserving
power maps. The freeness argument works for every positive exponent. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
open GLCSchemeModulePullback
namespace GLC1.ProjectiveLine.Cartier.PowerCover
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
open TwoChart Direct
open LaurentPolynomial (T)
variable (k : Type u) [Field k] (p : ℕ) [NeZero p]
local notation "L₀" => LaurentPolynomial k
local notation "P" => AlgHom.toRingHom (expand k p)
local notation "Q" => AlgHom.toRingHom (stretch k p)

private theorem off (i j : Fin p) (h : i ≠ j) :
    selectP k p (T ((i.val : ℤ) + -(j.val : ℤ))) = 0 := by
  apply LaurentPolynomial.ext
  intro m
  rw [selectP_coeff]
  change (Finsupp.single _ (1 : k) : ℤ →₀ k) _ = 0
  apply Finsupp.single_eq_of_ne
  intro he
  have e : (j.val : ℤ) ≡ i.val [ZMOD p] :=
    Int.modEq_iff_dvd.mpr ⟨m, by omega⟩
  unfold Int.ModEq at e
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at e
  exact h (Fin.ext (by omega))

private theorem uniqueSum (c : Fin p → L₀)
    (h : ∑ i, stretch k p (c i) * T (i.val : ℤ) = (0 : L₀)) (j : Fin p) :
    c j = 0 := by
  have e := congrArg (fun x : L₀ => selectP k p (x * T (-(j.val : ℤ)))) h
  dsimp only at e
  rw [Finset.sum_mul, map_sum, zero_mul, map_zero, Finset.sum_eq_single j] at e
  · rw [mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
      mul_one, select_stretch] at e
    exact e
  · intro i _ hi
    rw [mul_assoc, ← LaurentPolynomial.T_add, mul_comm, select_mul, off k p i j hi, zero_mul]
  · simp

def laurentBasis : Basis (Fin p) L₀ (restricted Q) := by
  let v : Fin p → restricted Q := fun i => T (i.val : ℤ)
  refine Basis.mk (v := v) (Fintype.linearIndependent_iff.mpr (fun c h => uniqueSum k p c h)) ?_
  let S := Submodule.span L₀ (Set.range v)
  suffices ∀ f : L₀, (show restricted Q from f) ∈ S from fun f _ => this f
  intro f
  induction f using LaurentPolynomial.induction_on' with
  | add a b ha hb => exact S.add_mem ha hb
  | C_mul_T n a =>
    have hp : (0 : ℤ) < p := by exact_mod_cast NeZero.pos p
    have hn := Int.emod_nonneg n hp.ne'
    have hl := Int.emod_lt_of_pos n hp
    let i : Fin p := ⟨(n % (p : ℤ)).toNat, by omega⟩
    have e : (show restricted Q from LaurentPolynomial.C a * T n) =
        (LaurentPolynomial.C a * T (n / (p : ℤ))) • v i := by
      change LaurentPolynomial.C a * T n =
        stretch k p (LaurentPolynomial.C a * T (n / (p : ℤ))) * T (i.val : ℤ)
      rw [← LaurentPolynomial.smul_eq_C_mul, ← LaurentPolynomial.smul_eq_C_mul, map_smul,
        stretch_T, smul_mul_assoc, ← LaurentPolynomial.T_add,
        show (i.val : ℤ) = n % (p : ℤ) from Int.toNat_of_nonneg hn, Int.ediv_add_emod]
    exact e.symm ▸ S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)

theorem laurentBasis_apply (i : Fin p) :
    laurentBasis k p i = (show restricted Q from T (i.val : ℤ)) :=
  by unfold laurentBasis; rw [Basis.mk_apply]

def chartBasis : Basis (Fin p) k[X] (restricted P) := by
  let v : Fin p → restricted P := fun i => (X : k[X]) ^ i.val
  refine Basis.mk (v := v) (Fintype.linearIndependent_iff.mpr ?_) ?_
  · intro c h j
    change ∑ i, expand k p (c i) * X ^ i.val = (0 : k[X]) at h
    have e := congrArg (toLaurent : k[X] →+* L₀) h
    rw [map_sum, map_zero] at e
    simp only [map_mul, ← stretch_chart, toLaurent_X_pow] at e
    exact toLaurent_injective ((uniqueSum k p (fun i => (c i).toLaurent) e j).trans
      (map_zero toLaurent).symm)
  let S := Submodule.span k[X] (Set.range v)
  suffices ∀ f : k[X], (show restricted P from f) ∈ S from fun f _ => this f
  intro f
  induction f using Polynomial.induction_on' with
  | add a b ha hb => exact S.add_mem ha hb
  | monomial n a =>
    let i : Fin p := ⟨n % p, Nat.mod_lt n (NeZero.pos p)⟩
    have e : (show restricted P from monomial n a) = (C a * X ^ (n / p)) • v i := by
      change monomial n a = expand k p (C a * X ^ (n / p)) * X ^ (n % p)
      rw [map_mul, expand_C, map_pow, expand_X, ← pow_mul, mul_assoc, ← pow_add,
        Nat.div_add_mod, C_mul_X_pow_eq_monomial]
    exact e.symm ▸ S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)

theorem chartBasis_apply (i : Fin p) :
    chartBasis k p i = (show restricted P from (X : k[X]) ^ i.val) :=
  by unfold chartBasis; rw [Basis.mk_apply]

theorem chart_rank : Module.finrank k[X] (restricted P) = p :=
  (Module.finrank_eq_card_basis (chartBasis k p)).trans (Fintype.card_fin p)

theorem laurent_rank : Module.finrank L₀ (restricted Q) = p :=
  (Module.finrank_eq_card_basis (laurentBasis k p)).trans (Fintype.card_fin p)

end
end GLC1.ProjectiveLine.Cartier.PowerCover
