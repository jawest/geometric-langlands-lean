import GLCTorusAtlas

/-!
# Normalizing the invariant cosimplicial rows

Codegeneracies restrict a covector to the coordinate hyperplanes. On
distinct basis inputs, any missing index therefore forces vanishing.
The surviving determinant in arity n lies in bidegree (n,n).
-/

set_option warningAsError true
open CategoryTheory SimplexCategory AlgebraicTopology
namespace GLCTorusAtlas
noncomputable section
universe u
variable {k : Type u} [Field k] {n p : ℕ}

def normalized (k : Type u) [Field k] (p : ℕ) : (n : ℕ) → Submodule k (Form k n p)
  | 0 => ⊤
  | n+1 => ⨅ i : Fin (n+1), LinearMap.ker (pull k p (σ i))

theorem mem_normalized {ω : Form k (n+1) p} :
    ω ∈ normalized k p (n+1) ↔ ∀ i : Fin (n+1), pull k p (σ i) ω = 0 := by
  simp only [normalized, Submodule.mem_iInf, LinearMap.mem_ker]
  rfl

theorem insert_basis (i : Fin (n+1)) (j : Fin n) :
    tangent k (σ i) (Pi.basisFun k (Fin n) j) = Pi.basisFun k _ (i.succAbove j) := by
  funext t
  induction t using Fin.succAboveCases i
  · rw [insert_zero]; simp [Pi.basisFun_apply, Pi.single_apply, Fin.ne_succAbove]
  · rw [insert_other]; simp [Pi.basisFun_apply, Pi.single_apply, Fin.succAbove_right_inj]

theorem above (h : n < p) (ω : Form k n p) : ω = 0 := by
  apply Basis.ext_alternating (Pi.basisFun k (Fin n))
  intro v hv
  have le := Fintype.card_le_of_injective v hv
  simp only [Fintype.card_fin] at le
  exact (not_le_of_gt h le).elim

theorem off_diagonal {ω : Form k n p} (h : ω ∈ normalized k p n) (hne : p ≠ n) :
    ω = 0 := by
  cases n with
  | zero => exact above (by omega) ω
  | succ n =>
    apply Basis.ext_alternating (Pi.basisFun k (Fin (n+1)))
    intro v hv
    have ns : ¬Function.Surjective v := by
      intro hs
      have hh := (Fintype.bijective_iff_injective_and_card v).mp ⟨hv, hs⟩
      exact hne (by simpa using hh.2)
    obtain ⟨i, hi⟩ := not_forall.mp ns
    have miss (j : Fin p) : v j ≠ i := fun e => hi ⟨j, e⟩
    choose t ht using fun j => Fin.exists_succAbove_eq (miss j)
    have e := DFunLike.congr_fun (mem_normalized.mp h i) (fun j => Pi.basisFun k (Fin n) (t j))
    simpa only [pull_apply, insert_basis, ht, AlternatingMap.zero_apply] using e

def volume (k : Type u) [Field k] (n : ℕ) : Form k n n := (Pi.basisFun k (Fin n)).det

theorem volume_basis :
    volume k n (Pi.basisFun k (Fin n)) = 1 := Basis.det_self _

theorem volume_ne_zero : volume k n ≠ 0 := Basis.det_ne_zero _

theorem normalized_top (k : Type u) [Field k] (n : ℕ) :
    normalized k n n = Submodule.span k {volume k n} := by
  apply le_antisymm
  · intro ω _
    rw [Submodule.mem_span_singleton]
    exact ⟨_, (ω.eq_smul_basis_det (Pi.basisFun k (Fin n))).symm⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    cases n with
    | zero => exact Submodule.mem_top
    | succ n => exact mem_normalized.mpr fun _ => above (Nat.lt_succ_self n) _

theorem normalized_other (k : Type u) [Field k] (hne : p ≠ n) :
    normalized k p n = ⊥ := by
  exact eq_bot_iff.mpr fun _ h => off_diagonal h hne

/-- The actual alternating-coface coboundary in Mathlib's complex. -/
def d (ω : Form k n p) : Form k (n+1) p :=
  (AlternatingCofaceMapComplex.objD (invariantRows k p) n).hom ω

theorem d_formula (ω : Form k n p) : d ω =
    ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • pull k p (δ i) ω := by
  rw [d, AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rfl

private theorem remote {ω : Form k n p} (h : ω ∈ normalized k p n)
    (i : Fin (n+2)) (j : Fin (n+1)) (a : i ≠ j.castSucc) (b : i ≠ j.succ) :
    pull k p (δ i ≫ σ j) ω = 0 := by
  cases n with
  | zero => fin_cases j; fin_cases i <;> contradiction
  | succ n =>
    rcases lt_or_gt_of_ne a with lt|gt
    · induction j using Fin.cases
      · exact (Fin.not_lt_zero i lt).elim
      · rename_i j
        induction i using Fin.lastCases
        · exact (not_lt_of_ge (Fin.le_last _) lt).elim
        · rename_i i
          have le : i ≤ j.castSucc := Fin.le_castSucc_iff.mpr (Fin.castSucc_lt_castSucc_iff.mp lt)
          rw [δ_comp_σ_of_le le, pull_comp, mem_normalized.mp h j, map_zero]
    · have lt : j.succ < i := lt_of_le_of_ne (Fin.castSucc_lt_iff_succ_le.mp gt) b.symm
      rw [δ_comp_σ_of_gt' lt, pull_comp, mem_normalized.mp h _, map_zero]

theorem d_normalized {ω : Form k n p} (h : ω ∈ normalized k p n) :
    d ω ∈ normalized k p (n+1) := by
  apply mem_normalized.mpr
  intro j
  rw [d_formula, map_sum]
  simp only [map_zsmul, ← pull_comp]
  rw [Fin.sum_univ_succAbove _ j.castSucc, Finset.sum_eq_single j]
  · rw [Fin.succAbove_of_le_castSucc _ _ le_rfl, δ_comp_σ_self, δ_comp_σ_succ,
      Fin.coe_castSucc, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
  · intro i _ hij
    have neq : j.castSucc.succAbove i ≠ j.succ := by
      rw [show j.succ = j.castSucc.succAbove j from
        (Fin.succAbove_of_le_castSucc _ _ le_rfl).symm]
      exact fun e => hij (Fin.succAbove_right_injective e)
    rw [remote h _ _ (Fin.succAbove_ne _ _) neq, smul_zero]
  · simp

theorem d_zero {ω : Form k n p} (h : ω ∈ normalized k p n) : d ω = 0 := by
  by_cases he : p = n
  · exact off_diagonal (d_normalized h) (by omega)
  rw [off_diagonal h he, d_formula]
  simp

theorem top_mem (ω : Form k n n) : ω ∈ normalized k n n := by
  rw [normalized_top, Submodule.mem_span_singleton]
  exact ⟨_, (ω.eq_smul_basis_det (Pi.basisFun k (Fin n))).symm⟩

/-- The invariant exterior algebra has zero internal differential.
The total convention is δ + (−1)^n dᵥ in bidegree (n,p). -/
def totalD (ω : Form k n p) : Form k (n+1) p × Form k n (p+1) :=
  (d ω, (-1 : k)^n • (0 : Form k n p →ₗ[k] Form k n (p+1)) ω)

theorem totalD_zero {ω : Form k n p} (h : ω ∈ normalized k p n) : totalD ω = 0 := by
  rw [totalD, d_zero h, LinearMap.zero_apply, smul_zero]
  rfl

/-- Each normalized diagonal, in total degree 2n, has its determinant coordinate. -/
def topEquiv (k : Type u) [Field k] (n : ℕ) : normalized k n n ≃ₗ[k] k where
  toFun ω := ω.val (Pi.basisFun k (Fin n))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := ⟨a • volume k n, top_mem _⟩
  left_inv ω := Subtype.ext (ω.val.eq_smul_basis_det (Pi.basisFun k (Fin n))).symm
  right_inv a := by
    change (a • volume k n) (Pi.basisFun k (Fin n)) = a
    rw [AlternatingMap.smul_apply, volume_basis, smul_eq_mul, mul_one]

end
end GLCTorusAtlas
