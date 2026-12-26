import GLCJetUpperGlue

namespace GLCJet.Sky
open DualNumber GLCJet.Incidence GLCJet.Upper
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800
variable (k : Type u) [Field k]
local notation "D" => k[ε]
local notation "P" => Polynomial k
local notation "sp" A:max => Spec (CommRingCat.of A)
local notation "Q" => patchRing k
attribute [local instance 2000] CommRing.toRing Ring.toSemiring

/-- A localized nilpotent can be written with nilpotent numerator. -/
theorem clear {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    (M : Submonoid R) [Algebra R S] [IsLocalization M S] (y : S) (hy : IsNilpotent y) :
    ∃ (s : S) (x : R), IsUnit s ∧ IsNilpotent x ∧ s * y = algebraMap R S x := by
  obtain ⟨⟨x,t⟩,e⟩ := IsLocalization.surj M y
  change y * algebraMap R S t.val = algebraMap R S x at e
  obtain ⟨n,hn⟩ : IsNilpotent (algebraMap R S x) := by
    rw [← e]
    obtain ⟨n,hn⟩ := hy
    exact ⟨n,by rw [mul_pow,hn,zero_mul]⟩
  rw [← map_pow] at hn
  obtain ⟨a,ha⟩ := (IsLocalization.map_eq_zero_iff M S _).mp hn
  refine ⟨_,a.val*x,(IsLocalization.map_units S a).mul (IsLocalization.map_units S t),?_,?_⟩
  · refine ⟨n+1,?_⟩
    rw [mul_pow,pow_succ a.val,pow_succ x,mul_assoc,← mul_assoc a.val,ha,zero_mul,mul_zero]
  · rw [mul_assoc,mul_comm _ y,e,map_mul]

def mark : PrimeSpectrum Q := ⟨_,(point_maximal k).isPrime⟩

theorem detect (x : Q) (hx : IsNilpotent x) (h : atZero k x = 0) : x = 0 := by
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ((nilpotent_iff k x).mp hx)
  rw [mul_comm,action,eta,← map_mul]
  rw [mul_comm,map_mul,eta,atZero_coeff] at h
  rw [h,map_zero]

theorem off {S : Type v} [CommRing S] (p : PrimeSpectrum Q)
    [Algebra Q S] [IsLocalization.AtPrime S p.asIdeal]
    (hp : p ≠ mark k) (y : S) (hy : IsNilpotent y) : y = 0 := by
  have h : ¬ (Ideal.span {eta k}).annihilator ≤ p.asIdeal :=
    fun h => hp (PrimeSpectrum.ext ((support_iff k _ p.isPrime).mp h))
  obtain ⟨r,hr,hp'⟩ := Set.not_subset.mp (show ¬ (↑(Ideal.span {eta k}).annihilator : Set Q)
    ⊆ p.asIdeal from h)
  obtain ⟨s,x,hs,hx,he⟩ := clear p.asIdeal.primeCompl y hy
  apply hs.mul_left_cancel
  rw [he,mul_zero]
  exact (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl S _).mpr
    ⟨⟨r,hp'⟩,Submodule.mem_annihilator.mp hr x ((nilpotent_iff k x).mp hx)⟩

theorem at_mark {S : Type v} [CommRing S] [Algebra Q S]
    [IsLocalization.AtPrime S (mark k).asIdeal]
    (a : S →+* D) (ha : ∀ x, a (algebraMap Q S x) = atZero k x)
    (y : S) (hy : IsNilpotent y) (h : a y = 0) : y = 0 := by
  obtain ⟨s,x,hs,hx,he⟩ := clear (mark k).asIdeal.primeCompl y hy
  apply hs.mul_left_cancel
  rw [he,mul_zero,detect k x hx (by rw [← ha,← he,map_mul,h,mul_zero]),map_zero]

end
end GLCJet.Sky
