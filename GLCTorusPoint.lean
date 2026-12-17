import GLCTorusCut

/-! # Decomposition of finite diagonals into single cells -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCTorusAW
noncomputable section
universe u
open GLCTorusFrame GLCTorusTotal GLCFoundations
variable (k : Type u) [Field k] {m n p q r s t : ℕ}

variable {k} {X : Double k}

def point (p q : ℕ) (x : Cell X p q) : Grid X := Pi.single p (Pi.single q x)

theorem point_eq (x : Cell X p q) : point p q x p q = x := by simp [point]

theorem point_ne (x : Cell X p q) (h : p ≠ r ∨ q ≠ s) : point p q x r s = 0 := by
  by_cases a : r = p
  · subst r
    simp [point, Pi.single_eq_of_ne (show s ≠ q by tauto)]
  · rw [point, Pi.single_eq_of_ne a]
    rfl

theorem point_on (x : Cell X p q) (h : p+q=n) : On n (point p q x) :=
  fun _ _ e => point_ne x (by omega)

theorem point_map (p q : ℕ) : ∃ f : Cell X p q →ₗ[k] Grid X, ∀ x, f x = point p q x := by
  refine ⟨{ toFun := point p q
            map_add' := ?_
            map_smul' := ?_ }, fun _ => rfl⟩
  · intro x y
    simp [point, Pi.single_add]
  · intro a x
    funext r s
    rw [RingHom.id_apply, Pi.smul_apply, Pi.smul_apply]
    by_cases h : p ≠ r ∨ q ≠ s
    · rw [point_ne _ h, point_ne _ h, smul_zero]
    · push_neg at h; obtain ⟨rfl,rfl⟩ := h; rw [point_eq, point_eq]

theorem point_add (x y : Cell X p q) : point p q (x+y) = point p q x + point p q y := by
  obtain ⟨f,h⟩ := point_map (X := X) p q
  rw [← h, ← h x, ← h y, map_add]

theorem point_sign (a : ℤ) (x : Cell X p q) : point p q (a • x) = a • point p q x := by
  obtain ⟨f,h⟩ := point_map (X := X) p q
  rw [← h, ← h x, map_zsmul]

theorem on_induct (P : Grid X → Prop) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (one : ∀ p q, p+q=n → ∀ x : Cell X p q, P (point p q x))
    {x : Grid X} (hx : On n x) : P x := by
  let f (a : ℕ × ℕ) := point a.1 a.2 (x a.1 a.2)
  have e : x = ∑ a ∈ Finset.antidiagonal n, f a := by
    funext p q
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single (p,q)]
    · exact (point_eq _).symm
    · rintro ⟨r,s⟩ _ h
      exact point_ne _ (by simp only [ne_eq, Prod.mk.injEq] at h; tauto)
    · intro h
      simp only [Finset.mem_antidiagonal] at h
      exact (point_eq _).trans (hx p q h)
  rw [e]
  generalize ht : Finset.antidiagonal n = t
  have hs : t ⊆ Finset.antidiagonal n := by rw [ht]
  clear ht
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact add _ _ (one _ _ (Finset.mem_antidiagonal.mp (hs (Finset.mem_insert_self a t))) _)
      (ih (Finset.Subset.trans (Finset.subset_insert a t) hs))

end
end GLCTorusAW
