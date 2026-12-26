import GLCJetMultiBasis

/-! Disjoint exponents on consecutive edges. -/
namespace GLCJet.MultiParts
noncomputable section
universe v
set_option autoImplicit false
set_option warningAsError true
variable {σ : Type v}

def join (a b : σ →₀ ℕ) : σ ⊕ σ →₀ ℕ := a.mapDomain Sum.inl + b.mapDomain Sum.inr

theorem degree_map (f : σ → σ ⊕ σ) (a : σ →₀ ℕ) :
    (a.mapDomain f).degree = a.degree := by
  induction a using Finsupp.induction with
  | zero => simp
  | single_add i n g _ _ ih =>
    rw [Finsupp.mapDomain_add,Finsupp.mapDomain_single,Finsupp.degree_add,Finsupp.degree_add,
      Finsupp.degree_single,Finsupp.degree_single,ih]

theorem join_degree (a b : σ →₀ ℕ) : (join a b).degree = a.degree + b.degree := by
  rw [join,Finsupp.degree_add,degree_map,degree_map]

theorem join_left (a b : σ →₀ ℕ) (i : σ) : join a b (Sum.inl i) = a i := by
  rw [join,Finsupp.add_apply,Finsupp.mapDomain_apply Sum.inl_injective,
    Finsupp.mapDomain_notin_range _ _ (by simp),add_zero]

theorem join_right (a b : σ →₀ ℕ) (i : σ) : join a b (Sum.inr i) = b i := by
  rw [join,Finsupp.add_apply,Finsupp.mapDomain_apply Sum.inr_injective,
    Finsupp.mapDomain_notin_range _ _ (by simp),zero_add]

theorem join_eq (a b d e : σ →₀ ℕ) : join a b = join d e ↔ a = d ∧ b = e := by
  constructor
  · intro h
    constructor
    · apply Finsupp.ext
      intro i
      rw [← join_left a b i,h,join_left]
    · apply Finsupp.ext
      intro i
      rw [← join_right a b i,h,join_right]
  · rintro ⟨rfl,rfl⟩; rfl
end
end GLCJet.MultiParts
