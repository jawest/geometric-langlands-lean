import GLCSpectralProjective

/-!
# The countable sum of the shifted exterior augmentations

We work on total modules with explicit degree pieces. The n-th target is
k[2n], concentrated in degree −2n. Its differential and ε action vanish.
The coproduct universal property is tested against arbitrary mixed targets.
-/

open DualNumber
namespace GLCSpectral
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000
variable (k : Type u) [Field k]
variable {V : Type v} [AddCommGroup V] [Module k V]
variable {W : Type w} [AddCommGroup W] [Module k W]

def trivialAction (G : ℤ → Submodule k V) : Mixed k V where
  gr := G
  diff := 0
  act := 0
  up := by simp
  down := by simp
  dd := by simp
  aa := by simp
  da := by simp

def shifted (n : ℕ) : Mixed k k :=
  trivialAction k (fun j => plain k (j+2*n))

def sumPiece (j : ℤ) : Submodule k (ℕ →₀ k) where
  carrier := {x | ∀ n : ℕ, j+2*n ≠ 0 → x n = 0}
  zero_mem' := by simp
  add_mem' := fun hx hy n h => by simp [hx n h, hy n h]
  smul_mem' := fun r _ hx n h => by simp [hx n h]

def sumTarget : Mixed k (ℕ →₀ k) := trivialAction k (sumPiece k)

def inj (n : ℕ) : k →ₗ[k] (ℕ →₀ k) := Finsupp.lsingle n

variable {k}

def dgMap (L : Mixed k V) (M : Mixed k W) (f : V →ₗ[k] W) : Prop :=
  (∀ j, ∀ x ∈ L.gr j, f x ∈ M.gr j) ∧
  (∀ x, f (L.act x) = M.act (f x)) ∧ ∀ x, f (L.diff x) = M.diff (f x)

theorem shifted_degree (n : ℕ) (j : ℤ) (x : k) :
    x ∈ (shifted k n).gr j ↔ (j+2*n ≠ 0 → x = 0) := by
  change x ∈ plain k (j+2*n) ↔ _
  by_cases h : j+2*(n : ℤ) = 0 <;> simp [plain, h]

theorem inj_dg (n : ℕ) : dgMap (shifted k n) (sumTarget k) (inj k n) := by
  refine ⟨?_, fun x => map_zero _, fun x => map_zero _⟩
  intro j x hx m h
  by_cases he : n = m
  · subst m
    rw [(shifted_degree n j x).mp hx h, map_zero]
    rfl
  · simp [inj, Finsupp.single_apply, he]

theorem sum_ext {f g : (ℕ →₀ k) →ₗ[k] V} (h : ∀ n, f.comp (inj k n) = g.comp (inj k n)) :
    f = g := Finsupp.lhom_ext' h

theorem sum_universal (M : Mixed k V) (f : ℕ → k →ₗ[k] V)
    (hf : ∀ n, dgMap (shifted k n) M (f n)) :
    ∃! F, dgMap (sumTarget k) M F ∧ ∀ n, F.comp (inj k n) = f n := by
  have h (n : ℕ) : (Finsupp.lsum k f).comp (inj k n) = f n := by
    apply LinearMap.ext
    intro x
    simp [inj, Finsupp.lsum_single]
  refine ⟨Finsupp.lsum k f, ⟨⟨?_, ?_, ?_⟩, h⟩, fun g hg =>
    sum_ext (fun n => (hg.2 n).trans (h n).symm)⟩
  · intro j x hx
    rw [Finsupp.lsum_apply, Finsupp.sum]
    apply Submodule.sum_mem
    intro n _
    exact (hf n).1 j _ ((shifted_degree n j _).mpr (hx n))
  · intro x
    change Finsupp.lsum k f 0 = _
    rw [map_zero, Finsupp.lsum_apply, Finsupp.sum, map_sum]
    symm
    apply Finset.sum_eq_zero
    intro n _
    exact ((hf n).2.1 (x n)).symm.trans (map_zero _)
  · intro x
    change Finsupp.lsum k f 0 = _
    rw [map_zero, Finsupp.lsum_apply, Finsupp.sum, map_sum]
    symm
    apply Finset.sum_eq_zero
    intro n _
    exact ((hf n).2.2 (x n)).symm.trans (map_zero _)

/-- The actual signed Hom differential into any augmentation-valued graded
space vanishes because each d(eₙ) is a multiple of ε. -/
theorem trivial_diff {G : ℤ → Submodule k V} {i : ℤ} {f : P k →ₗ[k] V}
    (hf : signed (trivialAction k G) i f) : homDiff (trivialAction k G) i f = 0 := by
  apply LinearMap.ext
  intro x
  have h : f (d k x) = 0 := by
    change f ((ε : k[ε]) • step k x) = 0
    rw [hf.2]
    exact smul_zero _
  simp [homDiff, h, trivialAction]

theorem signed_aug {M : Mixed k V} (ha : M.act = 0) {i : ℤ} {f : P k →ₗ[k] V}
    (hf : signed M i f) (a : k[ε]) (x : P k) :
    f (a • x) = aug k a • f x := by
  have he : a • x = a.fst • x + a.snd • ((ε : k[ε]) • x) := by
    conv => lhs; rw [(coordinates k a a.fst a.snd).mpr ⟨rfl,rfl⟩]
    rw [add_smul, smul_assoc, one_smul, smul_assoc]
  rw [he, map_add, map_smul, map_smul, hf.2, ha]
  simp [aug_fst]

/-- Identify degree-zero cochains to the actual shifted target with
the already computed even piece of Hom to the augmentation. -/
theorem shifted_signed (n : ℕ) (f : P k →ₗ[k] k) :
    signed (shifted k n) 0 f ↔ f ∈ toBase k (2*n) := by
  constructor
  · intro hf
    refine ⟨fun j x hx => ?_, fun a x => signed_aug (M := shifted k n) rfl hf a x⟩
    apply (shifted_degree n j _).mp
    simpa using hf.1 j x hx
  · intro hf
    refine ⟨fun j x hx => ?_, fun x => ?_⟩
    · rw [add_zero, shifted_degree]
      exact hf.1 j x hx
    · rw [hf.2]
      simp [aug_fst, shifted, trivialAction]

/-- Equality in degree-zero Hom modulo the actual signed boundaries. -/
def homotopic (M : Mixed k V) (f g : P k →ₗ[k] V) : Prop :=
  ∃ h, signed M (-1) h ∧ homDiff M (-1) h = f - g

theorem trivial_homotopic (G : ℤ → Submodule k V) (f g : P k →ₗ[k] V) :
    homotopic (trivialAction k G) f g ↔ f = g := by
  constructor
  · rintro ⟨h, hh, he⟩
    apply LinearMap.ext
    intro x
    apply sub_eq_zero.mp
    change (f-g) x = 0
    rw [← he, trivial_diff hh, LinearMap.zero_apply]
  · rintro rfl
    refine ⟨0, by simp [signed], ?_⟩
    apply LinearMap.ext
    intro x
    simp [homDiff]

end
end GLCSpectral
