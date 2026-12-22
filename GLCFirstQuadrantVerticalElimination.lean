import GLCFirstQuadrantElimination

open CategoryTheory
open GLCAmitsurAugmentation GLCFirstQuadrantCoordinates GLCFirstQuadrantElimination
noncomputable section
universe u
namespace GLCFirstQuadrantVerticalElimination
set_option autoImplicit false
variable {A : Type u} [CommRing A]
local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable (K : HomologicalComplex₂ (ModuleCat.{u} A) up up)
local notation "T" => K.total up

/-- The leading vertical coordinate is closed provided the total differential
vanishes through that column; the element need not be a total cycle. -/
theorem leading_closed (p q n : ℕ) (e : p+q=n)
    (z : (T).X n) (hz : BelowZero K n p z)
    (hd : BelowZero K (n+1) (p+1) ((T).d n (n+1) z)) :
    (K.X p).d q (q+1) (project K p q n e z) = 0 := by
  cases p with
  | zero =>
    have h : q=n := by omega
    subst q
    change (K.X 0).d n (n+1) ((edge K).f n z) = 0
    rw [apply_comp_eq_comp ((edge K).comm n (n+1))]
    exact hd 0 (n+1) (by omega) (Nat.zero_lt_succ 0)
  | succ p =>
    have h := apply_comp_eq (differential_to_interior K p q n (by omega)) z
    rw [hd (p+1) (q+1) (by omega) (Nat.lt_succ_self _)] at h
    change 0 = (K.d p (p+1)).f (q+1) (project K p (q+1) n (by omega) z) +
      ((-1 : ℤˣ)^(p+1)) • ((K.X (p+1)).d q (q+1) (project K (p+1) q n e z)) at h
    rw [hz p (q+1) (by omega) (Nat.lt_succ_self p), map_zero, zero_add] at h
    exact (smul_eq_zero_iff_eq ((-1 : ℤˣ)^(p+1))).mp h.symm

/-- Exactness in positive vertical degrees permits deletion of a leading
coordinate by a signed vertical primitive without creating lower columns. -/
theorem erase_leading (p q n : ℕ) (e : p+(q+1)=n+1)
    (hex : (K.X p).ExactAt (q+1)) (z : (T).X (n+1))
    (hz : BelowZero K (n+1) p z)
    (hd : BelowZero K (n+2) (p+1) ((T).d (n+1) (n+2) z)) :
    ∃ b : (T).X n, BelowZero K n p b ∧ BelowZero K (n+1) (p+1) (z-(T).d n (n+1) b) := by
  have hclosed := leading_closed K p (q+1) (n+1) e z hz hd
  rw [HomologicalComplex.exactAt_iff' _ q (q+1) (q+2) (by simp)
    (by simp only [CochainComplex.next]; rfl), ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hex
  obtain ⟨v, hv⟩ := (hex (project K p (q+1) (n+1) e z)).mp hclosed
  change (K.X p).d q (q+1) v = project K p (q+1) (n+1) e z at hv
  let b := K.ιTotal up p q n (by change p+q=n; omega) (((-1 : ℤˣ)^p) • v)
  refine ⟨b, ?_, ?_⟩
  · intro i j eh hi
    exact project_other_insertion K p q i j n _ eh (by omega) _
  · have hb : (T).d n (n+1) b =
        K.ιTotal up (p+1) q (n+1) (by change p+1+q=n+1; omega)
          ((K.d p (p+1)).f q (((-1 : ℤˣ)^p) • v)) +
        K.ιTotal up p (q+1) (n+1) e (project K p (q+1) (n+1) e z) := by
      unfold b
      rw [d_insertion, map_units_smul ((K.X p).d q (q+1)), map_units_smul (K.ιTotal _ _ _ _ _),
        smul_smul, unit_powers_square, one_smul, hv]
    intro i j eh hi
    rw [map_sub, hb, map_add, project_other_insertion K (p+1) q i j (n+1) _ eh (by omega), zero_add]
    by_cases h : i=p
    · subst i
      have hj : j=q+1 := by omega
      subst j
      rw [project_insertion, sub_self]
    · rw [project_other_insertion K p (q+1) i j (n+1) e eh (by omega), hz i j eh (by omega), sub_zero]


/-- Remove all coordinates with positive vertical degree, modulo a total boundary.
The hypothesis is also suited to a primitive whose differential lies in the
bottom row; no condition is imposed on that bottom differential. -/
theorem erase_through (hex : ∀ p q : ℕ, (K.X p).ExactAt (q+1))
    (n k : ℕ) (hk : k ≤ n+1) (z : (T).X (n+1))
    (hd : BelowZero K (n+2) k ((T).d (n+1) (n+2) z)) :
    ∃ b : (T).X n, BelowZero K (n+1) k (z-(T).d n (n+1) b) := by
  induction k with
  | zero =>
    exact ⟨0, fun i j e h => False.elim (Nat.not_lt_zero i h)⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih (by omega) (below_mono K hd (by omega))
    have hs : (T).d (n+1) (n+2) (z - (T).d n (n+1) b) = (T).d (n+1) (n+2) z := by
      rw [map_sub, ← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]; simp
    have he : k + ((n-k)+1) = n+1 := by omega
    obtain ⟨c, _, hc⟩ := erase_leading K k (n-k) n he (hex _ _)
      (z - (T).d n (n+1) b) hb (by rw [hs]; exact hd)
    refine ⟨b+c, ?_⟩
    rw [map_add, ← sub_sub]
    exact hc

/-- After deleting the upper degrees, projection and inclusion along the bottom
summand recover the total element exactly. -/
theorem bottom_representation (n : ℕ) (z : (T).X n) (hz : BelowZero K n n z) :
    K.ιTotal up n 0 n (by rfl) (project K n 0 n (by rfl) z) = z := by
  apply element_ext
  intro i j e
  by_cases h : i=n
  · subst i
    have he : j=0 := by omega
    subst j
    rw [project_insertion]
  · rw [project_other_insertion K n 0 i j n _ e (by omega), hz i j e (by omega)]

end GLCFirstQuadrantVerticalElimination
