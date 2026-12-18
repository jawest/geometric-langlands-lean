import GLCSpectralKoszulTest

/-! # Graded direct sum of the even translates and the telescope relation -/

open CategoryTheory
open scoped Polynomial TensorProduct
open LaurentPolynomial
namespace GLCSpectral.Koszul.Telescope
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {i : ℤ}

open Finsupp
abbrev Stages (V : Type u) [AddCommGroup V] := ℕ →₀ V

def each (f : Module.End k V) : Module.End k (Stages V) := mapRange.linearMap f

theorem each_at (f : Module.End k V) (x : Stages V) (n : ℕ) :
    each f x n = f (x n) := rfl

theorem each_single (f : Module.End k V) (n : ℕ) (x : V) :
    each f (single n x) = single n (f x) := mapRange_single (hf := map_zero f)

variable (C : Data k V)

/-- Stage n contains M[2n]. The differential on each even shift is unchanged. -/
def pieces (j : ℤ) : Submodule k (Stages V) where
  carrier := {x | ∀ n : ℕ, x n ∈ C.gr (j + 2*n)}
  zero_mem' _ := Submodule.zero_mem _
  add_mem' hx hy n := Submodule.add_mem _ (hx n) (hy n)
  smul_mem' a _ hx n := Submodule.smul_mem _ a (hx n)

theorem piece_single (n : ℕ) {x : V} (h : x ∈ C.gr (i + 2*n)) :
    single n x ∈ pieces C i := by
  intro j
  by_cases e : n = j
  · subst j; rwa [single_eq_same]
  · rw [single_eq_of_ne e]
    exact Submodule.zero_mem _

def stages : Data k (Stages V) where
  gr := pieces C
  δ := each C.δ
  T := each C.T
  up j x h n := by
    rw [each_at,show j+1+2*(n:ℤ) = j+2*n+1 by omega]
    exact C.up _ _ (h n)
  two j x h n := by
    rw [each_at,show j+2+2*(n:ℤ) = j+2*n+2 by omega]
    exact C.two _ _ (h n)
  sq x := Finsupp.ext (fun n => C.sq (x n))
  commute x := Finsupp.ext (fun n => C.commute (x n))

def advance : Module.End k (Stages V) :=
  (lmapDomain V k Nat.succ).comp (each C.T)

def gap : Module.End k (Stages V) := LinearMap.id - advance C

theorem gap_single (n : ℕ) (x : V) :
    gap C (single n x) = single n x - single (n+1) (C.T x) := by
  change single n x - mapDomain Nat.succ (each C.T (single n x)) = _
  rw [each_single,mapDomain_single]

theorem gap_zero (x : Stages V) : gap C x 0 = x 0 := by
  change x 0 - mapDomain Nat.succ (each C.T x) 0 = _
  rw [mapDomain_notin_range _ _ (by simp),sub_zero]

theorem gap_succ (x : Stages V) (n : ℕ) : gap C x (n+1) = x (n+1) - C.T (x n) := by
  change x (n+1) - mapDomain Nat.succ (each C.T x) (Nat.succ n) = _
  rw [mapDomain_apply Nat.succ_injective]
  rfl

theorem gap_injective : Function.Injective (gap C) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply Finsupp.ext
  intro n
  have e (j : ℕ) : gap C x j = 0 := DFunLike.congr_fun hx j
  induction n with
  | zero => exact (gap_zero C x).symm.trans (e 0)
  | succ n ih =>
    have h := e (n+1)
    rw [gap_succ,ih,zero_apply,map_zero,sub_zero] at h
    exact h

theorem gap_degree (j : ℤ) (x : Stages V) (h : x ∈ pieces C j) :
    gap C x ∈ pieces C j := by
  rintro (_|n)
  · rw [gap_zero]; exact h 0
  · rw [gap_succ]
    apply Submodule.sub_mem _ (h _)
    rw [show j + 2*((n+1 : ℕ) : ℤ) = j + 2*n + 2 by omega]
    exact C.two _ _ (h n)

theorem gap_reflect (x : Stages V) (h : gap C x ∈ pieces C i) : x ∈ pieces C i := by
  intro n
  induction n with
  | zero => rw [← gap_zero C]; exact h 0
  | succ n ih =>
    have e := h (n+1)
    rw [gap_succ] at e
    rw [← sub_add_cancel (x (n+1)) (C.T (x n))]
    apply Submodule.add_mem _ e
    rw [show i + 2*((n+1 : ℕ) : ℤ) = i + 2*n + 2 by omega]
    exact C.two _ _ ih

end
end GLCSpectral.Koszul.Telescope
