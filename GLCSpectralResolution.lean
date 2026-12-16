import GLCSpectralExterior

/-!
# A signed semifree resolution of the augmentation module

The free basis has strictly triangular differential. The contracting
homotopy of the augmented complex is only required to be k-linear.
-/

open DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
variable (k : Type u) [Field k]

def step : Module.End k (P k) where
  toFun x := Finsupp.onFinset (x.support.image Nat.pred) (fun n => x (n+1))
    fun n h => Finset.mem_image.mpr ⟨n+1, Finsupp.mem_support_iff.mpr h, rfl⟩
  map_add' _ _ := Finsupp.ext fun _ => rfl
  map_smul' _ _ := Finsupp.ext fun _ => rfl

theorem step_apply (x : P k) (n : ℕ) : step k x n = x (n+1) := rfl

theorem step_scalar (a : k[ε]) (x : P k) : step k (a • x) = a • step k x :=
  Finsupp.ext fun _ => rfl

theorem step_degree {i : ℤ} {x : P k} (h : x ∈ piece k i) :
    step k x ∈ piece k (i+2) := by
  intro n
  rw [step_apply, show i+2+2*(n : ℤ) = i+2*((n+1 : ℕ) : ℤ) by omega]
  exact h _

theorem step_gen (n : ℕ) : step k (gen k (n+1)) = gen k n := by
  apply Finsupp.ext
  intro m
  simp [step_apply, gen, Finsupp.single_apply]

def d : Module.End k (P k) := (ε : k[ε]) • step k

theorem d_apply (x : P k) (n : ℕ) : d k x n = ε * x (n+1) := rfl

theorem d_degree {i : ℤ} {x : P k} (h : x ∈ piece k i) : d k x ∈ piece k (i+1) := by
  rw [show i+1 = -1+(i+2) by omega]
  exact action_degree k (generators k).2.1 (step_degree k h)

theorem d_eps (x : P k) : d k ((ε : k[ε]) • x) = 0 ∧ (ε : k[ε]) • d k x = 0 := by
  simp [d, step_scalar, smul_smul]

theorem square_zero (x : P k) : d k (d k x) = 0 := (d_eps k (step k x)).1

theorem leibniz {i : ℤ} {a : k[ε]} (ha : a ∈ part k i) (x : P k) :
    d k (a • x) = dA k a • x + sign k i • (a • d k x) := by
  simp only [d, LinearMap.smul_apply, step_scalar, dA, LinearMap.zero_apply, zero_smul,
    zero_add, smul_smul, mul_comm (ε : k[ε]) a]
  by_cases h : i = 0
  · simp [h, sign]
  have he : a * ε = 0 := by apply TrivSqZeroExt.ext <;> simp [ha.1 h]
  simp [he]

theorem d_gen : d k (gen k 0) = 0 ∧ ∀ n, d k (gen k (n+1)) = (ε : k[ε]) • gen k n := by
  constructor
  · apply Finsupp.ext
    intro n
    simp [d_apply, gen, Finsupp.single_apply]
  · intro n
    simp [d, step_gen]

/-- Stage r is the direct sum of the first r free summands. -/
def stage (r : ℕ) : Submodule k[ε] (P k) where
  carrier := {x | ∀ n ≥ r, x n = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy n hn => by simp [hx n hn, hy n hn]
  smul_mem' := fun a x hx n hn => by simp [hx n hn]

theorem stages (r : ℕ) : stage k r ≤ stage k (r+1) ∧
    gen k r ∈ stage k (r+1) ∧ ∀ x ∈ stage k (r+1), d k x ∈ stage k r := by
  refine ⟨fun _ h n hn => h n (by omega), ?_, ?_⟩
  · intro n hn
    simp [gen, Finsupp.single_apply, show r ≠ n by omega]
  · intro x hx n hn
    rw [d_apply, hx (n+1) (by omega), mul_zero]

theorem exhaustive (x : P k) : ∃ r, x ∈ stage k r := by
  refine ⟨x.support.sup id + 1, ?_⟩
  intro n hn
  by_contra h
  have hle : n ≤ x.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr h)
  omega

def coeff (n : ℕ) : P k →ₗ[k] k where
  toFun x := (x n).fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coeff_aug (n : ℕ) (a : k[ε]) (x : P k) :
    coeff k n (a • x) = aug k a * coeff k n x := rfl

theorem coeff_gen (n : ℕ) : coeff k n (gen k n) = 1 := by
  simp [coeff, gen]

def proj := coeff k 0

theorem projection : Function.Surjective (proj k) ∧
    (∀ x, proj k (d k x) = 0) ∧ ∀ i ≠ 0, ∀ x ∈ piece k i, proj k x = 0 := by
  refine ⟨fun a => ⟨a • gen k 0, by simp [proj, coeff_gen]⟩, ?_, ?_⟩
  · intro x
    simp [proj, coeff, d_apply]
  · intro i hi x hx
    exact (hx 0).1 (by omega)

/-- Send εeₙ to eₙ₊₁ and eₙ to zero. -/
def contract : Module.End k (P k) where
  toFun x := Finsupp.onFinset (x.support.image Nat.succ)
    (fun n => match n with
      | 0 => 0
      | m+1 => TrivSqZeroExt.inl (x m).snd) (by
        rintro (_|m) h
        · exact (h rfl).elim
        · refine Finset.mem_image.mpr ⟨m, Finsupp.mem_support_iff.mpr ?_, rfl⟩
          intro hm
          apply h
          simp [hm])
  map_add' x y := by
    apply Finsupp.ext
    rintro (_|n) <;> simp
  map_smul' a x := by
    apply Finsupp.ext
    rintro (_|n) <;> simp
    apply TrivSqZeroExt.ext <;> simp

theorem contract_apply (x : P k) :
    contract k x 0 = 0 ∧ ∀ n, contract k x (n+1) = TrivSqZeroExt.inl (x n).snd :=
  ⟨rfl, fun _ => rfl⟩

theorem contract_degree {i : ℤ} {x : P k} (hx : x ∈ piece k i) :
    contract k x ∈ piece k (i-1) := by
  rintro (_|n)
  · rw [(contract_apply k x).1]
    exact Submodule.zero_mem _
  · rw [(contract_apply k x).2]
    exact ⟨fun h => (hx n).2 (by omega), fun _ => rfl⟩

theorem contraction (x : P k) :
    d k (contract k x) + contract k (d k x) = x - proj k x • gen k 0 := by
  apply Finsupp.ext
  rintro (_|n) <;> apply TrivSqZeroExt.ext <;>
    simp [d_apply, (contract_apply k _).1, (contract_apply k _).2, proj, coeff,
      gen, Finsupp.single_apply]

/-- Degreewise exactness at the augmentation kernel, including degree zero. -/
theorem exact_iff (i : ℤ) (x : P k) (hx : x ∈ piece k i) :
    d k x = 0 ∧ proj k x = 0 ↔ ∃ y ∈ piece k (i-1), d k y = x := by
  constructor
  · rintro ⟨hd, hp⟩
    refine ⟨contract k x, contract_degree k hx, ?_⟩
    simpa [hd, hp] using contraction k x
  · rintro ⟨y, _, rfl⟩
    exact ⟨square_zero k y, (projection k).2.1 y⟩

end
end GLCSpectral
