import GLCSimplexFaces

/-! Pointwise combinatorics of prepending the first vertex. -/
namespace GLCFacePrepend
set_option autoImplicit false
set_option warningAsError true

def prepend {n m : ℕ} (f : Fin (n+1) → Fin (m+1)) : Fin (n+2) → Fin (m+1) :=
  Fin.cases 0 f

@[simp] theorem prepend_zero {n m : ℕ} (f : Fin (n+1) → Fin (m+1)) :
    prepend f 0 = 0 := rfl

@[simp] theorem prepend_succ {n m : ℕ} (f : Fin (n+1) → Fin (m+1)) (x : Fin (n+1)) :
    prepend f x.succ = f x := rfl

theorem append_injective_only {n m : ℕ} {f : Fin (n+1) → Fin (m+1)} :
    Function.Injective (prepend f) → Function.Injective f := by
  intro h a b hab
  exact Fin.succ_injective _ (h (show prepend f a.succ = prepend f b.succ from hab))

theorem prepend_injective_iff {n m : ℕ} {f : Fin (n+1) → Fin (m+1)} (hm : Monotone f) :
    Function.Injective (prepend f) ↔ Function.Injective f ∧ f 0 ≠ 0 := by
  constructor
  · intro h
    refine ⟨append_injective_only h, ?_⟩
    intro hf
    have e : prepend f ((0 : Fin (n+1)).succ) = prepend f 0 := hf
    exact Fin.succ_ne_zero _ (h e)
  · rintro ⟨hi,h0⟩ a b hab
    have nz (z : Fin (n+1)) : f z ≠ 0 := by
      intro hz
      have hle := hm (Fin.zero_le z)
      rw [hz] at hle
      exact h0 (le_antisymm hle (Fin.zero_le _))
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ b => exact (nz b hab.symm).elim
    | succ a =>
      cases b using Fin.cases with
      | zero => exact (nz a hab).elim
      | succ b => exact congrArg Fin.succ (hi hab)

/-- The full-simplex contraction's prepend operator preserves the
degenerate generators, regardless of where a repetition occurs. -/
theorem prepend_preserves_degenerate {n m : ℕ} {f : Fin (n+1) → Fin (m+1)}
    (h : ¬Function.Injective f) : ¬Function.Injective (prepend f) :=
  fun hh => h (append_injective_only hh)

end GLCFacePrepend
