import GLCAffineCartierFraction
import Mathlib.RingTheory.Coprime.Lemmas

/-! Split a fraction on D(fg) between D(f) and D(g), even if f and g have common factors. -/

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace GLC1.ProjectiveLine.Cohomology
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

open AlgebraicGeometry GLCAffineCartier.Forms Polynomial
theorem bezout_squares {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (x y : R) : ∃ a b : R, a * x ^ 2 + b * y ^ 2 = x * y := by
  let d := IsBezout.gcd x y
  obtain ⟨x', hx⟩ : d ∣ x := IsBezout.gcd_dvd_left x y
  obtain ⟨y', hy⟩ : d ∣ y := IsBezout.gcd_dvd_right x y
  by_cases h : d = 0
  · exact ⟨0, 0, by rw [hx, h]; simp⟩
  have hc : IsCoprime x' y' := by
    obtain ⟨r, s, he⟩ := IsBezout.gcd_eq_sum x y
    refine ⟨r, s, mul_left_cancel₀ h ?_⟩
    calc
      _ = r * (d * x') + s * (d * y') := by ring
      _ = d * 1 := by rw [← hx, ← hy, he, mul_one]
  obtain ⟨a, b, hab⟩ := hc.pow (m := 2) (n := 2)
  refine ⟨a * x' * y', b * x' * y', ?_⟩
  rw [hx, hy]
  calc
    _ = (a * x' ^ 2 + b * y' ^ 2) * ((d * x') * (d * y')) := by ring
    _ = _ := by rw [hab, one_mul]

section
variable {R A B C : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [CommRing A] [CommRing B] [CommRing C]

private theorem decompose (x y m : R) (i : R →+* A) (j : R →+* B)
    (l : A →+* C) (r : B →+* C) (t : R →+* C)
    (il : ∀ a, l (i a) = t a) (jr : ∀ a, r (j a) = t a)
    (hx : IsUnit (i x)) (hy : IsUnit (j y)) (c : C) (hc : c * t (x * y) = t m) :
    ∃ a b, l a - r b = c := by
  obtain ⟨u, v, e⟩ := bezout_squares x y
  obtain ⟨a, ha⟩ : i x ^ 2 ∣ i (m * v) := (hx.pow 2).dvd
  obtain ⟨b, hb⟩ : j y ^ 2 ∣ j (-(m * u)) := (hy.pow 2).dvd
  have X : IsUnit (t x) := il x ▸ hx.map l
  have Y : IsUnit (t y) := jr y ▸ hy.map r
  have fa := congrArg l ha.symm
  have fb := congrArg r hb.symm
  simp only [map_mul, map_pow, il, map_neg, jr] at fa fb
  refine ⟨a, b, ((X.mul Y).pow 2).mul_right_cancel ?_⟩
  rw [map_mul] at hc
  have eq := congrArg t e
  simp only [map_add, map_mul, map_pow] at eq
  calc
    _ = (t x ^ 2 * l a) * t y ^ 2 - (t y ^ 2 * r b) * t x ^ 2 := by ring
    _ = t m * (t u * t x ^ 2 + t v * t y ^ 2) := by rw [fa, fb]; ring
    _ = _ := by rw [eq, ← hc]; ring
end

variable {k : Type u} [Field k]
local notation "A" => line k

private theorem denominator (f g : k[X])
    (c : Γ(A, PrimeSpectrum.basicOpen f ⊓ PrimeSpectrum.basicOpen g)) :
    ∃ n : ℕ, ∃ m : k[X],
      c * poly _ (f ^ n * g ^ n) = poly _ m := by
  revert c
  rw [← PrimeSpectrum.basicOpen_mul]
  intro c
  obtain ⟨z, hz⟩ := StructureSheaf.toBasicOpen_surjective k[X] (f*g) c
  obtain ⟨n, m, hm⟩ := IsLocalization.Away.surj (f*g) z
  refine ⟨n, m, ?_⟩
  rw [← map_pow] at hm
  have he := congrArg (StructureSheaf.toBasicOpen k[X] (f*g)) hm
  rw [map_mul, hz] at he
  rw [← mul_pow]
  unfold poly
  rw [← StructureSheaf.localization_toBasicOpen]
  exact he

theorem partial_fractions (U V : (A).Opens) (c : Γ(A, U ⊓ V)) :
    ∃ a : Γ(A, U), ∃ b : Γ(A, V),
      (A).presheaf.map (homOfLE inf_le_left).op a -
        (A).presheaf.map (homOfLE inf_le_right).op b = c := by
  obtain ⟨f, rfl⟩ := principal U
  obtain ⟨g, rfl⟩ := principal V
  obtain ⟨n, m, hm⟩ := denominator f g c
  refine decompose (f ^ n) (g ^ n) m (poly _) (poly _)
    ((A).presheaf.map (homOfLE inf_le_left).op).hom
    ((A).presheaf.map (homOfLE inf_le_right).op).hom (poly _) ?_ ?_ ?_ ?_ c hm
  · intro a
    exact congrArg (fun u => u a) (StructureSheaf.toOpen_res k[X] _ _ (homOfLE inf_le_left))
  · intro a
    exact congrArg (fun u => u a) (StructureSheaf.toOpen_res k[X] _ _ (homOfLE inf_le_right))
  · rw [map_pow]
    exact (StructureSheaf.isUnit_to_basicOpen_self k[X] f).pow _
  · rw [map_pow]
    exact (StructureSheaf.isUnit_to_basicOpen_self k[X] g).pow _

end
end GLC1.ProjectiveLine.Cohomology
