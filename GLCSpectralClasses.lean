import GLCSpectralResolution

/-!
# Positive self-classes for the exterior augmentation

Use the signed endomorphism complex of the semifree resolution. Products
are induced by composition modulo boundaries. Projection to the augmentation
detects the degree-two class and its square. No stack comparison is assumed.
-/

open DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 300000
variable (k : Type u) [Field k]

/-- Homogeneous maps to the augmentation. The target has zero differential
and lives in degree zero. The sign on the augmentation action is trivial. -/
def toBase (i : ℤ) : Submodule k (P k →ₗ[k] k) where
  carrier := {f | (∀ j, ∀ x ∈ piece k j, j+i ≠ 0 → f x = 0) ∧
    ∀ a : k[ε], ∀ x, f (a • x) = aug k a * f x}
  zero_mem' := by simp
  add_mem' := fun hf hg => ⟨fun j x hx h => by simp [hf.1 j x hx h, hg.1 j x hx h],
    fun a x => by simp [hf.2, hg.2, mul_add]⟩
  smul_mem' := fun r _ hf => ⟨fun j x hx h => by simp [hf.1 j x hx h],
    fun a x => by simp [hf.2, mul_left_comm]⟩

theorem base_differential (i : ℤ) (f : toBase k i) :
    (0 : Module.End k k).comp f.val - sign k i • f.val.comp (d k) = 0 := by
  ext x
  simp [d, f.property.2, aug_fst]

theorem coeff_degree (n : ℕ) : coeff k n ∈ toBase k (2*n) :=
  ⟨fun _ _ hx h => (hx n).1 h, coeff_aug k n⟩

/-- With zero differential the whole even Hom piece is its cohomology. -/
def evenHom (n : ℕ) : toBase k (2*n) ≃ₗ[k] k where
  toFun f := f.val (gen k n)
  invFun r := r • (⟨coeff k n, coeff_degree k n⟩ : toBase k (2*n))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  right_inv r := by change r • coeff k n (gen k n) = r; simp [coeff_gen]
  left_inv f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change f.val (gen k n) • coeff k n x = f.val x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, smul_add, hx, hy]
    | single m a =>
      rw [show Finsupp.single m a = a • gen k m by simp [gen, Finsupp.smul_single],
        coeff_aug, f.property.2]
      by_cases h : m = n
      · simp [h, coeff_gen, mul_comm]
      · rw [f.property.1 _ _ (gen_degree k m) (by omega)]
        simp [coeff, gen, Finsupp.single_apply, h]

/-- Signed linearity on the exterior generator. -/
def cochain (i : ℤ) : Submodule k ((P k →ₗ[k] P k)) where
  carrier := {f | (∀ j, ∀ x ∈ piece k j, f x ∈ piece k (j+i)) ∧
    ∀ x, f ((ε : k[ε]) • x) = sign k i • ((ε : k[ε]) • f x)}
  zero_mem' := by simp
  add_mem' := fun hf hg => ⟨fun j x hx => Submodule.add_mem _ (hf.1 j x hx) (hg.1 j x hx),
    fun x => by simp [hf.2, hg.2, smul_add]⟩
  smul_mem' := fun r _ hf => ⟨fun j x hx => Submodule.smul_mem _ r (hf.1 j x hx),
    fun x => by simp only [LinearMap.smul_apply, hf.2, smul_comm r (sign k i),
      smul_comm r (ε : k[ε])]⟩

theorem signed_linear {i j : ℤ} {f : (P k →ₗ[k] P k)} (hf : f ∈ cochain k i)
    {a : k[ε]} (ha : a ∈ part k j) (x : P k) :
    f (a • x) = sign k (i*j) • (a • f x) := by
  have he := (coordinates k a a.fst a.snd).mpr ⟨rfl,rfl⟩
  by_cases h : j = 0
  · rw [ha.2 (by omega), zero_smul, add_zero] at he
    rw [he, h]
    simp [sign, smul_assoc]
  rw [ha.1 h, zero_smul, zero_add] at he
  by_cases hj : j = -1
  · rw [he, hj, smul_assoc, smul_assoc, map_smul, hf.2, smul_comm a.snd (sign k i)]
    simp [sign, zpow_neg, ← inv_zpow]
  · rw [ha.2 hj, zero_smul] at he
    simp [he]

def delta (i : ℤ) (f : (P k →ₗ[k] P k)) : (P k →ₗ[k] P k) :=
  (d k).comp f - sign k i • f.comp (d k)

theorem delta_degree {i : ℤ} {f : (P k →ₗ[k] P k)} (hf : f ∈ cochain k i) :
    delta k i f ∈ cochain k (i+1) := by
  constructor
  · intro j x hx
    apply Submodule.sub_mem
    · rw [← add_assoc]
      exact d_degree k (hf.1 j x hx)
    · apply Submodule.smul_mem
      rw [show j+(i+1) = (j+1)+i by omega]
      exact hf.1 _ _ (d_degree k hx)
  · intro x
    have kill : (ε : k[ε]) • f (d k x) = 0 := by
      simp [d, hf.2, smul_comm (ε : k[ε]) (sign k i), smul_smul]
    simp [kill, delta, hf.2, (d_eps k _).1, (d_eps k _).2, smul_sub,
      smul_comm (ε : k[ε]) (sign k i)]

theorem delta_square (i : ℤ) (f : (P k →ₗ[k] P k)) :
    delta k (i+1) (delta k i f) = 0 := by
  apply LinearMap.ext
  intro x
  simp [delta, sign_succ, square_zero]

theorem comp_degree {i j : ℤ} {f g : (P k →ₗ[k] P k)} (hf : f ∈ cochain k i)
    (hg : g ∈ cochain k j) : f.comp g ∈ cochain k (i+j) := by
  constructor
  · intro l x hx
    rw [show l+(i+j) = l+j+i by omega]
    exact hf.1 _ _ (hg.1 _ _ hx)
  · intro x
    simp [hf.2, hg.2, sign, zpow_add₀ (neg_ne_zero.mpr (one_ne_zero : (1 : k) ≠ 0)),
      smul_smul, mul_comm]

theorem delta_comp (i j : ℤ) (f g : (P k →ₗ[k] P k)) :
    delta k (i+j) (f.comp g) =
      (delta k i f).comp g + sign k i • f.comp (delta k j g) := by
  apply LinearMap.ext
  intro x
  simp [delta, sign, zpow_add₀ (neg_ne_zero.mpr (one_ne_zero : (1 : k) ≠ 0)),
    smul_sub, smul_smul]

def cycles (i : ℤ) : Submodule k ((P k →ₗ[k] P k)) where
  carrier := {f | f ∈ cochain k i ∧ delta k i f = 0}
  zero_mem' := ⟨Submodule.zero_mem _, by apply LinearMap.ext; intro x; simp [delta]⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨Submodule.add_mem _ hf.1 hg.1, ?_⟩
    rw [show delta k i (f+g) = delta k i f + delta k i g by
      apply LinearMap.ext; intro x; simp [delta, smul_add, add_sub_add_comm],
      hf.2, hg.2, add_zero]
  smul_mem' := by
    intro a f hf
    refine ⟨Submodule.smul_mem _ a hf.1, ?_⟩
    rw [show delta k i (a • f) = a • delta k i f by
      apply LinearMap.ext; intro x; simp [delta, smul_sub, smul_comm a (sign k i)],
      hf.2, smul_zero]

def differential (i : ℤ) : cochain k (i-1) →ₗ[k] cycles k i where
  toFun f := ⟨delta k (i-1) f.val, by
    constructor
    · simpa using delta_degree k f.property
    · simpa using delta_square k (i-1) f.val⟩
  map_add' f g := by
    apply Subtype.ext
    change delta k _ (f.val+g.val) = delta k _ f.val + delta k _ g.val
    apply LinearMap.ext; intro x; simp [delta, smul_add, add_sub_add_comm]
  map_smul' a f := by
    apply Subtype.ext
    change delta k (i-1) (a • f.val) = a • delta k (i-1) f.val
    apply LinearMap.ext; intro x; simp [delta, smul_sub, smul_comm a (sign k (i-1))]

/-- Two cocycles represent the same class exactly when their difference
lies in the image of the signed differential. -/
def modulo (i : ℤ) : Setoid (cycles k i) where
  r f g := ∃ h, (differential k i h).val = f.val - g.val
  iseqv := by
    constructor
    · intro f
      refine ⟨0, ?_⟩
      rw [map_zero]
      apply LinearMap.ext
      intro x
      change (0 : P k) = f.val x - f.val x
      simp
    · rintro f g ⟨h, he⟩
      refine ⟨(-1 : k) • h, ?_⟩
      rw [map_smul]
      change (-1 : k) • (differential k i h).val = _
      rw [he]
      apply LinearMap.ext
      intro x
      simp
    · rintro f g l ⟨s, hs⟩ ⟨t, ht⟩
      refine ⟨s+t, ?_⟩
      rw [map_add]
      change (differential k i s).val + (differential k i t).val = _
      rw [hs, ht]
      apply LinearMap.ext
      intro x
      simp

abbrev H (i : ℤ) := Quotient (modulo k i)

def cl {i : ℤ} (f : cycles k i) : H k i := Quotient.mk _ f

instance zeroH (i : ℤ) : Zero (H k i) := ⟨cl k 0⟩

def compose (f g : cycles k 2) : cycles k 4 :=
  ⟨f.val.comp g.val, comp_degree k (i := 2) (j := 2) f.property.1 g.property.1, by
    rw [show (4 : ℤ) = 2+2 by decide, delta_comp, f.property.2, g.property.2]
    simp⟩

/-- Composition on the actual quotient, with the two boundary corrections. -/
def product (x y : H k 2) : H k 4 :=
  Quotient.liftOn₂ x y (fun f g => cl k (compose k f g)) (by
    rintro f g f' g' ⟨s, hs⟩ ⟨t, ht⟩
    apply Quotient.sound
    refine ⟨(⟨s.val.comp g.val, comp_degree k (i := 1) (j := 2) s.property g.property.1⟩ : cochain k (4-1)) +
      ⟨f'.val.comp t.val, comp_degree k (i := 2) (j := 1) f'.property.1 t.property⟩, ?_⟩
    rw [map_add]
    change delta k (1+2) (s.val.comp g.val) + delta k (2+1) (f'.val.comp t.val) =
      f.val.comp g.val - f'.val.comp g'.val
    have es : delta k 1 s.val = f.val - f'.val := hs
    have et : delta k 1 t.val = g.val - g'.val := ht
    rw [delta_comp, delta_comp, g.property.2, f'.property.2, es, et]
    apply LinearMap.ext
    intro a
    norm_num [sign])

def shiftCycle : cycles k 2 :=
  ⟨step k, ⟨fun _ _ h => step_degree k h, fun x => by norm_num [step_scalar, sign]⟩, by
    apply LinearMap.ext
    intro x
    norm_num [delta, d, step_scalar, sign]⟩

def generator : H k 2 := cl k (shiftCycle k)

theorem read_shift : (proj k).comp (shiftCycle k).val = coeff k 1 ∧
    (proj k).comp (compose k (shiftCycle k) (shiftCycle k)).val = coeff k 2 :=
  ⟨rfl, rfl⟩

theorem proj_kills (i : ℤ) (h : cochain k i) (x : P k) :
    proj k (delta k i h.val x) = 0 := by
  have kill : proj k (h.val (d k x)) = 0 := by
    simp [d, h.property.2, proj, coeff_aug, aug_fst]
  simp [delta, kill, (projection k).2.1]

theorem detected {i : ℤ} (f : cycles k i) (x : P k) (h : proj k (f.val x) ≠ 0) :
    (cl k f : H k i) ≠ 0 := by
  intro he
  change Quotient.mk (modulo k i) f = Quotient.mk (modulo k i) 0 at he
  obtain ⟨g, hg⟩ := Quotient.exact he
  change (differential k i g).val = f.val - 0 at hg
  have hz : f.val - 0 = f.val := by
    apply LinearMap.ext
    intro y
    simp
  rw [hz] at hg
  rw [← hg] at h
  exact h (proj_kills k _ g x)

theorem generator_ne_zero : generator k ≠ 0 := by
  apply detected k (shiftCycle k) (gen k 1)
  change coeff k 1 (gen k 1) ≠ 0
  rw [coeff_gen]
  exact one_ne_zero

theorem square_ne_zero : product k (generator k) (generator k) ≠ 0 := by
  apply detected k (compose k (shiftCycle k) (shiftCycle k)) (gen k 2)
  change coeff k 2 (gen k 2) ≠ 0
  rw [coeff_gen]
  exact one_ne_zero

/-- Compare with the ordinary complex k concentrated in degree zero. -/
def plain (i : ℤ) : Submodule k k := if i = 0 then ⊤ else ⊥

theorem plain_degree_two (f : ∀ i, plain k i →ₗ[k] plain k (i+2)) :
    ∀ i, f i = 0 := by
  intro i
  apply LinearMap.ext
  intro x
  by_cases h : i = 0
  · apply Subtype.ext
    simpa [plain, h] using (f i x).property
  · have hx : x = 0 := Subtype.ext (by simpa [plain, h] using x.property)
    simp [hx]

end
end GLCSpectral
