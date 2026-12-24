import GLCSecondJetsDiagonal
import GLCJetLocalUnits

open Algebra TensorProduct
namespace GLCJet.SecondDiagonal
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]

def diff1 (a : A) : Three k A := point1 k A a - point0 k A a
def diff2 (a : A) : Three k A := point2 k A a - point0 k A a
def genIdeal : Ideal (Three k A) :=
  Ideal.span (Set.range (diff1 k A) ∪ Set.range (diff2 k A))

theorem diff1_in_gen (a : A) : diff1 k A a ∈ genIdeal k A :=
  Ideal.subset_span (Or.inl ⟨a,rfl⟩)
theorem diff2_in_gen (a : A) : diff2 k A a ∈ genIdeal k A :=
  Ideal.subset_span (Or.inr ⟨a,rfl⟩)

theorem gen_le_total : genIdeal k A ≤ totalIdeal k A := by
  rw [genIdeal, Ideal.span_le]
  rintro _ (⟨a,rfl⟩ | ⟨a,rfl⟩)
  · change collapse k A (point1 k A a - point0 k A a) = 0
    rw [map_sub, collapse_point1, collapse_point0, sub_self]
  · change collapse k A (point2 k A a - point0 k A a) = 0
    rw [map_sub, collapse_point2, collapse_point0, sub_self]

def modGen : Three k A →ₐ[k] (Three k A ⧸ genIdeal k A) :=
  Ideal.Quotient.mkₐ k _

theorem modGen_point1 (a : A) : modGen k A (point1 k A a) = modGen k A (point0 k A a) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (diff1_in_gen k A a)

theorem modGen_point2 (a : A) : modGen k A (point2 k A a) = modGen k A (point0 k A a) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (diff2_in_gen k A a)

theorem points_multiply (a b c : A) :
    point0 k A a * (point1 k A b * point2 k A c) =
      a ⊗ₜ[k] (b ⊗ₜ[k] c) := by
  change (a ⊗ₜ[k] ((1 : A) ⊗ₜ[k] (1 : A))) *
    (((1 : A) ⊗ₜ[k] (b ⊗ₜ[k] (1 : A))) * ((1 : A) ⊗ₜ[k] ((1 : A) ⊗ₜ[k] c))) = _
  simp only [TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem modGen_comp_collapse : modGen k A = ((modGen k A).comp (point0 k A)).comp (collapse k A) := by
  apply Algebra.TensorProduct.ext'
  intro a bc
  induction bc using TensorProduct.induction_on with
  | zero => simp
  | tmul b c =>
    change modGen k A (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
      modGen k A (point0 k A (collapse k A (a ⊗ₜ[k] (b ⊗ₜ[k] c))))
    rw [collapse_tmul, ← points_multiply, map_mul, map_mul, modGen_point1, modGen_point2]
    simp only [map_mul]
  | add b c hb hc =>
    simpa only [tmul_add, map_add] using congrArg₂ (· + ·) hb hc

theorem gen_eq_total : genIdeal k A = totalIdeal k A := by
  apply le_antisymm (gen_le_total k A)
  intro z hz
  change collapse k A z = 0 at hz
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change modGen k A z = 0
  have e := AlgHom.congr_fun (modGen_comp_collapse k A) z
  rw [e, AlgHom.comp_apply, hz, map_zero]

variable (n : ℕ)
abbrev FiniteThree := Three k A ⧸ totalIdeal k A ^ (n+1)

theorem unit_point1 {R : Type v} [CommRing R] (f : FiniteThree k A n →+* R)
    (a : A) (h : IsUnit (f (Ideal.Quotient.mk _ (point0 k A a)))) :
    IsUnit (f (Ideal.Quotient.mk _ (point1 k A a))) := by
  apply GLCJet.LocalUnits.isUnit_other_endpoint (totalIdeal k A) n f _ h
  exact (gen_le_total k A) (diff1_in_gen k A a)

theorem unit_point2 {R : Type v} [CommRing R] (f : FiniteThree k A n →+* R)
    (a : A) (h : IsUnit (f (Ideal.Quotient.mk _ (point0 k A a)))) :
    IsUnit (f (Ideal.Quotient.mk _ (point2 k A a))) := by
  apply GLCJet.LocalUnits.isUnit_other_endpoint (totalIdeal k A) n f _ h
  exact (gen_le_total k A) (diff2_in_gen k A a)

end
end GLCJet.SecondDiagonal
