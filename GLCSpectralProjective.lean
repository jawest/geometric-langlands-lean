import GLCSpectralClasses

/-!
# The exterior resolution maps acyclic targets to acyclic Hom complexes

A target comes with the degree −1 action of the exterior generator.
An arbitrary cycle out of the resolution has a primitive defined one
free generator at a time. This checks the K-projective test directly.
-/

open DualNumber
namespace GLCSpectral
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

variable (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V]

/-- Only the displayed degree submodules and operator laws are needed.
The result applies without boundedness or a chosen splitting into degrees. -/
structure Mixed where
  gr : ℤ → Submodule k V
  diff : V →ₗ[k] V
  act : V →ₗ[k] V
  up : ∀ j, ∀ x ∈ gr j, diff x ∈ gr (j+1)
  down : ∀ j, ∀ x ∈ gr j, act x ∈ gr (j-1)
  dd : ∀ x, diff (diff x) = 0
  aa : ∀ x, act (act x) = 0
  da : ∀ x, diff (act x) = -act (diff x)

variable {k V} (M : Mixed k V)

def acyclic : Prop := ∀ j, ∀ x ∈ M.gr j, M.diff x = 0 →
  ∃ y ∈ M.gr (j-1), M.diff y = x

def signed (i : ℤ) (f : P k →ₗ[k] V) : Prop :=
  (∀ j, ∀ x ∈ piece k j, f x ∈ M.gr (j+i)) ∧
  ∀ x, f ((ε : k[ε]) • x) = sign k i • M.act (f x)

def homDiff (i : ℤ) (f : P k →ₗ[k] V) : P k →ₗ[k] V :=
  M.diff.comp f - sign k i • f.comp (d k)

theorem homDiff_signed {i : ℤ} {f : P k →ₗ[k] V} (hf : signed M i f) :
    signed M (i+1) (homDiff M i f) := by
  constructor
  · intro j x hx
    apply Submodule.sub_mem
    · rw [← add_assoc]
      exact M.up _ _ (hf.1 _ _ hx)
    · apply Submodule.smul_mem
      rw [show j+(i+1) = j+1+i by omega]
      exact hf.1 _ _ (d_degree k hx)
  · intro x
    have kill : M.act (f (d k x)) = 0 := by simp [d, hf.2, M.aa]
    simp [homDiff, hf.2, M.da, (d_eps k _).1, sign_succ, kill]

theorem homDiff_square (i : ℤ) (f : P k →ₗ[k] V) :
    homDiff M (i+1) (homDiff M i f) = 0 := by
  apply LinearMap.ext
  intro x
  simp [homDiff, sign_succ, square_zero, M.dd]

/-- Both Koszul factors occur when the differential hits a free generator. -/
theorem homDiff_succ {i : ℤ} {f : P k →ₗ[k] V} (hf : signed M i f) (n : ℕ) :
    homDiff M i f (gen k (n+1)) = M.diff (f (gen k (n+1))) - M.act (f (gen k n)) := by
  have hs : sign k i * sign k i = 1 := by
    rw [sign, ← mul_zpow]
    simp
  simp [homDiff, (d_gen k).2, hf.2, smul_smul, hs]

def cell (i : ℤ) (x : V) : k[ε] →ₗ[k] V where
  toFun a := a.fst • x + a.snd • sign k i • M.act x
  map_add' a b := by simp [add_smul, add_add_add_comm]
  map_smul' r a := by simp [smul_add, smul_smul, mul_assoc]

def extend (i : ℤ) (y : ℕ → V) : P k →ₗ[k] V := Finsupp.lsum k (fun n => cell M i (y n))

theorem extend_gen (i : ℤ) (y : ℕ → V) (n : ℕ) : extend M i y (gen k n) = y n := by
  simp [extend, gen, Finsupp.lsum_single, cell]

theorem extend_signed (i : ℤ) {y : ℕ → V} (hy : ∀ n : ℕ, y n ∈ M.gr (-2*n+i)) :
    signed M i (extend M i y) := by
  constructor
  · intro j x hx
    rw [extend, Finsupp.lsum_apply, Finsupp.sum]
    apply Submodule.sum_mem
    intro n _
    apply Submodule.add_mem
    · by_cases h : j + 2*(n : ℤ) = 0
      · rw [show j+i = -2*(n : ℤ)+i by omega]
        exact Submodule.smul_mem _ _ (hy n)
      · rw [(hx n).1 h, zero_smul]
        exact Submodule.zero_mem _
    · by_cases h : j + 2*(n : ℤ) = -1
      · rw [show j+i = -2*(n : ℤ)+i-1 by omega]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (M.down _ _ (hy n)))
      · rw [(hx n).2 h, zero_smul]
        exact Submodule.zero_mem _
  · intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [smul_add, hx, hy]
    | single n a =>
      simp [Finsupp.smul_single, extend, Finsupp.lsum_single, cell, M.aa,
        smul_comm (sign k i) a.fst]

theorem signed_ext {i : ℤ} {f g : P k →ₗ[k] V} (hf : signed M i f) (hg : signed M i g)
    (h : ∀ n, f (gen k n) = g (gen k n)) : f = g := by
  apply Finsupp.lhom_ext
  intro n a
  have he : Finsupp.single n a =
      a.fst • gen k n + a.snd • ((ε : k[ε]) • gen k n) := by
    rw [gen, Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single,
      ← Finsupp.single_add, smul_eq_mul, mul_one, ← (coordinates k a a.fst a.snd).mpr ⟨rfl,rfl⟩]
  simp only [he, map_add, map_smul, hf.2, hg.2, h]

/-- Lift successively along the semifree filtration. The invariant on yₙ
makes f(eₙ₊₁) + εyₙ closed, even for an unbounded target. -/
theorem primitives (ha : acyclic M) {i : ℤ} {f : P k →ₗ[k] V}
    (hf : signed M i f) (hc : homDiff M i f = 0) :
    ∃ y : ℕ → V, (∀ n : ℕ, y n ∈ M.gr (-2*n+(i-1))) ∧ M.diff (y 0) = f (gen k 0) ∧
      ∀ n, M.diff (y (n+1)) = f (gen k (n+1)) + M.act (y n) := by
  have hz : M.diff (f (gen k 0)) = 0 := by
    simpa [homDiff, (d_gen k).1] using DFunLike.congr_fun hc (gen k 0)
  have hs (n : ℕ) : M.diff (f (gen k (n+1))) = M.act (f (gen k n)) := by
    apply sub_eq_zero.mp
    rw [← homDiff_succ M hf, hc, LinearMap.zero_apply]
  let S (n : ℕ) := {y : V // y ∈ M.gr (-2*n+(i-1)) ∧
    M.act (M.diff y) = M.act (f (gen k n))}
  have start : ∃ y : S 0, M.diff y.val = f (gen k 0) := by
    obtain ⟨y, hy, he⟩ := ha _ _ (hf.1 _ _ (gen_degree k 0)) hz
    exact ⟨⟨y, by simpa using hy, by rw [he]⟩, he⟩
  have nextCell (n : ℕ) (y : S n) :
      ∃ z : S (n+1), M.diff z.val = f (gen k (n+1)) + M.act y.val := by
    have hclosed : M.diff (f (gen k (n+1)) + M.act y.val) = 0 := by
      rw [map_add, hs, M.da, y.property.2, add_neg_cancel]
    have hdeg : M.act y.val ∈ M.gr (-2*((n+1 : ℕ) : ℤ)+i) := by
      rw [show -2*((n+1 : ℕ) : ℤ)+i = -2*n+(i-1)-1 by omega]
      exact M.down _ _ y.property.1
    obtain ⟨z, hz', he⟩ := ha _ _
      (Submodule.add_mem _ (hf.1 _ _ (gen_degree k (n+1))) hdeg) hclosed
    refine ⟨⟨z, ?_, by simp [he, M.aa]⟩, he⟩
    rw [← add_sub_assoc]
    exact hz'
  let z : ∀ n, S n := Nat.rec (motive := S) start.choose
    (fun n y => (nextCell n y).choose)
  exact ⟨fun n => (z n).val, fun n => (z n).property.1, start.choose_spec,
    fun n => (nextCell n (z n)).choose_spec⟩

/-- Every signed cycle of any degree into an acyclic target is a boundary. -/
theorem k_projective (ha : acyclic M) {i : ℤ} {f : P k →ₗ[k] V}
    (hf : signed M i f) (hc : homDiff M i f = 0) :
    ∃ h, signed M (i-1) h ∧ homDiff M (i-1) h = f := by
  obtain ⟨y, hy, h0, hs⟩ := primitives M ha hf hc
  have h := extend_signed M (i-1) hy
  refine ⟨_, h, signed_ext M ?_ hf ?_⟩
  · simpa using homDiff_signed M h
  · rintro (_|n)
    · simp [homDiff, (d_gen k).1, extend_gen, h0]
    · rw [homDiff_succ M h, extend_gen, extend_gen, hs, add_sub_cancel_right]

end
end GLCSpectral
