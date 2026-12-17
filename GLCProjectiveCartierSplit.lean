import GLCProjectiveCartierLaurent

/-! Contraction onto the two zero-differential terms. The maps in both
degrees are linear over the coefficient-preserving power substitution. -/

open Polynomial KaehlerDifferential
open LaurentPolynomial (T invert)
namespace GLC1.ProjectiveLine.Cartier
noncomputable section
universe u
open TwoChart Forms DeRham Cech Sections
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

section
variable {k : Type u} [CommRing k] {V W : Type u} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- A specified two-term splitting. The degree-zero and degree-one frames
can differ even when their coordinate spaces are the same. -/
structure Split (d : V →ₗ[k] V) (B : Type u) [AddCommGroup B] [Module k B] where
  i₀ : B →ₗ[k] V
  i₁ : B →ₗ[k] V
  c₀ : V →ₗ[k] B
  c₁ : V →ₗ[k] B
  h : V →ₗ[k] V
  closed : ∀ x, d (i₀ x) = 0
  kills : ∀ x, c₁ (d x) = 0
  left₀ : ∀ x, c₀ (i₀ x) = x
  left₁ : ∀ x, c₁ (i₁ x) = x
  hom₀ : ∀ x, i₀ (c₀ x) + h (d x) = x
  hom₁ : ∀ x, i₁ (c₁ x) + d (h x) = x

namespace Split
variable {d : V →ₗ[k] V} {B : Type u} [AddCommGroup B] [Module k B] (s : Split d B)

def zero : LinearMap.ker d ≃ₗ[k] B where
  toFun x := s.c₀ x
  invFun y := ⟨s.i₀ y, s.closed y⟩
  left_inv x := Subtype.ext (by
    have e := s.hom₀ x
    rw [LinearMap.mem_ker.mp x.property, map_zero, add_zero] at e
    exact e)
  right_inv := s.left₀
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _

include s in
theorem exact : LinearMap.range d = LinearMap.ker s.c₁ := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact s.kills y
  · intro hx
    have h := s.hom₁ x
    rw [LinearMap.mem_ker.mp hx, map_zero, zero_add] at h
    exact ⟨s.h x, h⟩

def one : (V ⧸ LinearMap.range d) ≃ₗ[k] B :=
  (Submodule.quotEquivOfEq _ _ s.exact).trans
    (s.c₁.quotKerEquivOfSurjective (fun x => ⟨_, s.left₁ x⟩))

theorem one_mk (x : V) : s.one (Submodule.Quotient.mk x) = s.c₁ x := rfl

/-- Transport the splitting through two coordinate isomorphisms. -/
def transport (s : Split d V) (D' : W →ₗ[k] W) (a b : W ≃ₗ[k] V)
    (comm : ∀ x, b (D' x) = d (a x)) : Split D' W where
  i₀ := a.symm.toLinearMap.comp (s.i₀.comp a.toLinearMap)
  i₁ := b.symm.toLinearMap.comp (s.i₁.comp b.toLinearMap)
  c₀ := a.symm.toLinearMap.comp (s.c₀.comp a.toLinearMap)
  c₁ := b.symm.toLinearMap.comp (s.c₁.comp b.toLinearMap)
  h := a.symm.toLinearMap.comp (s.h.comp b.toLinearMap)
  closed x := by apply b.injective; simp [comm, s.closed]
  kills x := by simp [comm, s.kills]
  left₀ x := by simp [s.left₀]
  left₁ x := by simp [s.left₁]
  hom₀ x := by apply a.injective; simp [comm, s.hom₀]
  hom₁ x := by apply b.injective; simp [comm, s.hom₁]

end Split
end

variable (k : Type u) [Field k]
local notation "L₀" => LaurentPolynomial k

/-- Divide the coefficient in mode m by m. In characteristic p this
vanishes on the resonant modes, including zero and negative multiples of p. -/
def primitive : L₀ →ₗ[k] L₀ where
  toFun f := Finsupp.onFinset f.support (fun m => f m / (m : k)) fun m h =>
    Finsupp.mem_support_iff.mpr fun he => h (by dsimp; rw [he, zero_div])
  map_add' f g := by
    apply LaurentPolynomial.ext
    intro m
    exact add_div (f m) (g m) (m : k)
  map_smul' a f := by
    apply LaurentPolynomial.ext
    intro m
    exact mul_div_assoc a (f m) (m : k)

theorem primitive_coeff (f : L₀) (m : ℤ) : primitive k f m = f m / (m : k) := rfl

variable (p : ℕ) [CharP k p] [NeZero p]

omit [NeZero p] in
theorem euler_stretch (f : L₀) : euler k (stretch k p f) = 0 := by
  apply LaurentPolynomial.ext
  intro m
  rw [euler_coeff]
  by_cases h : (p : ℤ) ∣ m
  · rw [(CharP.intCast_eq_zero_iff k p m).mpr h, mul_zero]; rfl
  · rw [stretch_miss k p f h, zero_mul]; rfl

theorem select_euler (f : L₀) : selectP k p (euler k f) = 0 := by
  apply LaurentPolynomial.ext
  intro m
  rw [selectP_coeff, euler_coeff, (CharP.intCast_eq_zero_iff k p _).mpr (dvd_mul_right _ _),
    mul_zero]
  rfl

theorem split_log (f : L₀) :
    stretch k p (selectP k p f) + euler k (primitive k f) = f := by
  apply LaurentPolynomial.ext
  intro m
  rw [Finsupp.add_apply, euler_coeff, primitive_coeff]
  by_cases h : (p : ℤ) ∣ m
  · rw [(CharP.intCast_eq_zero_iff k p m).mpr h, mul_zero, add_zero]
    obtain ⟨i, rfl⟩ := h
    exact congrArg (fun u : L₀ => u i) (select_stretch k p (selectP k p f))
  · rw [stretch_miss k p _ h, zero_add, div_mul_cancel₀ _ (mt
      (CharP.intCast_eq_zero_iff k p m).mp h)]

def logSplit : Split (euler k) L₀ where
  i₀ := (stretch k p).toLinearMap
  i₁ := (stretch k p).toLinearMap
  c₀ := selectP k p
  c₁ := selectP k p
  h := primitive k
  closed := euler_stretch k p
  kills := select_euler k p
  left₀ := select_stretch k p
  left₁ := select_stretch k p
  hom₁ := split_log k p
  hom₀ f := by
    have h : primitive k (euler k f) = euler k (primitive k f) := by
      apply LaurentPolynomial.ext
      intro m
      rw [primitive_coeff, euler_coeff, euler_coeff, primitive_coeff, div_mul_eq_mul_div]
    rw [h]
    exact split_log k p f

end
end GLC1.ProjectiveLine.Cartier
