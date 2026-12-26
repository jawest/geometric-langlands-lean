import GLCJetIncidenceTest
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! The residue ring and the equations forced by a compatible pair of ring maps. -/
namespace GLCJet.Infiber
open DualNumber GLCJet.Incidence GLCJet.LineSlTwo.Gr
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option maxRecDepth 2400
variable (k : Type u) [Field k]
local notation "D" => k[ε]
local notation "P" => Polynomial k
local notation "ConeRing" => (MvPolynomial (Fin 3) k ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)

theorem reduce_scalar (a : k) : reduce k (algebraMap k D a) = a := rfl

theorem reduce_kernel : RingHom.ker (reduce k) = Ideal.span {(ε : D)} := by
  ext z
  rw [RingHom.mem_ker,Ideal.mem_span_singleton]
  constructor
  · intro h
    have a : ε * z = (0 : D) := by
      apply TrivSqZeroExt.ext
      · simp
      · rw [DualNumber.snd_mul]
        change TrivSqZeroExt.fst z = 0 at h
        simp [h]
    obtain ⟨w,hw⟩ := (eps_exact z).mp a
    exact ⟨w,hw.symm⟩
  · rintro ⟨w,rfl⟩
    rw [map_mul,show reduce k ε = 0 from rfl,zero_mul]

def residue : (D ⧸ Ideal.span {(ε : D)}) ≃+* k :=
  (Ideal.quotEquivOfEq (reduce_kernel k).symm).trans
    (RingHom.quotientKerEquivOfRightInverse (f := reduce k)
      (g := algebraMap k D) (reduce_scalar k))

theorem residue_mk (z : D) :
    residue k (Ideal.Quotient.mk _ z) = reduce k z := rfl

def chartRing : Polynomial (D ⧸ Ideal.span {(ε : D)}) ≃+* P :=
  Polynomial.mapEquiv (residue k)

theorem chartRing_C (z : D) :
    chartRing k (Polynomial.C (Ideal.Quotient.mk _ z)) = Polynomial.C (reduce k z) := by
  exact Polynomial.map_C (R := D ⧸ Ideal.span {(ε : D)}) (S := k)
    (a := Ideal.Quotient.mk _ z) (residue k)

theorem chartRing_X : chartRing k Polynomial.X = Polynomial.X := by
  exact Polynomial.map_X (R := D ⧸ Ideal.span {(ε : D)}) (S := k) (residue k)

variable {W : Type v} [CommRing W]

theorem factors (g : D →+* W) (hg : g ε = 0) (z : D) :
    g (algebraMap k D (reduce k z)) = g z := by
  have h : algebraMap k D (reduce k z) - z ∈ RingHom.ker (reduce k) := by
    rw [RingHom.mem_ker,map_sub,reduce_scalar,sub_self]
  rw [reduce_kernel,Ideal.mem_span_singleton] at h
  obtain ⟨a,ha⟩ := h
  exact sub_eq_zero.mp (by rw [← map_sub,ha,map_mul,hg,zero_mul])

theorem diag_coordinates :
    diagonalPoint k (eC k) = 0 ∧ diagonalPoint k (fC k) = 0 ∧
      diagonalPoint k (hC k) = 2 * ε := diagonal_reads k

variable [CharZero k]

/-- The pivot forces t=0. The signed diagonal then forces ε=0 even
when the common receiving ring has zero divisors. -/
theorem forced (b : Bool) (f : T →+* W) (g : D →+* W)
    (h : ∀ z : ConeRing, f (chart k b z) = g (diagonalPoint k z)) :
    f (t k) = 0 ∧ g ε = 0 := by
  obtain ⟨he,hf,hh⟩ := diag_coordinates k
  have hp : diagonalPoint k (pivot k b) = 0 := by cases b <;> assumption
  have ht := h (pivot k b)
  rw [primary,hp,map_zero] at ht
  refine ⟨ht,?_⟩
  have h2 : g (2 * ε) = 0 := by
    rw [← hh,← h]
    cases b
    · change f (north k (hC k)) = 0
      rw [north_h,map_mul,ht,mul_zero]
    · change f (south k (hC k)) = 0
      rw [south_h,map_mul,ht,mul_zero]
  have u := (isUnit_iff_ne_zero.mpr (by norm_num : (2:k) ≠ 0)).map (g.comp (algebraMap k D))
  rw [RingHom.comp_apply,map_ofNat] at u
  rw [map_mul] at h2
  exact u.mul_left_cancel (h2.trans (mul_zero _).symm)

end
end GLCJet.Infiber
