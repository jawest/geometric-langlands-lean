import GLCProjectiveNilFramesQuartic
import GLCProjectiveNilFramesHorizontal

/-! A nonconstant prescribed reduction over ℚ[ε]/(ε²) lifts through order four. Check both restrictions and the nonzero cubic coefficient on the lifted zero chart. -/

open CategoryTheory AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.NilFrames
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
open Polynomial NilGauge
variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

namespace Quartic
open Cubic (onLine factors read_iso line_square glued line form Horizontal)
open TwoChart

def K : Ideal D := Ideal.span {ε^2}
def reduce := Ideal.Quotient.mk K

theorem square_kernel : RingHom.ker reduce ^ 2 = 0 := by
  rw [reduce,Ideal.mk_ker,K,Ideal.span_singleton_pow,← pow_mul,
    show 2 * 2 = (4 : ℕ) from rfl,fourth,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot]

theorem first : reduce ε ≠ 0 := by
  intro h
  obtain ⟨x,hx⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  apply third
  calc
    ε^3 = ε^2 * ε := by ring
    _ = ε^2 * (ε^2*x) := congrArg (ε^2 * ·) hx
    _ = 0 := by rw [← mul_assoc,← pow_add,show 2+2 = (4 : ℕ) from rfl,fourth,zero_mul]

theorem reduced_equation :
    overlap reduce mixed = product (chart reduce m⁻¹)⁻¹ (chart reduce m) := by
  rw [equation,overlap_product,map_inv]

def frame := onLine reduced_equation

theorem read_frame : Cubic.read frame = factors (chart reduce m⁻¹) (chart reduce m) :=
  read_iso (line_square reduced_equation)

theorem nonconstant : (Cubic.read frame Side.infinity).val.coeff 1 ≠ 0 := by
  rw [read_frame]
  change (chart reduce m).val.coeff 1 ≠ 0
  rw [chart_val,coeff_map,val]
  simpa [coeff_C,coeff_one] using first

theorem actual :
    ∃ (g : glued (line mixed) ≅ glued (line 1)) (l : glued (form mixed) ≅ glued (form 1)),
      Horizontal ℚ ((compatible_iff mixed (potentials m m)).mpr
        (logarithmic_product m m).symm) Cubic.trivial g l ∧
      Restricts reduce g frame ∧ Restricts reduce l (formMap frame) ∧
      (Cubic.read g Side.zero).val.coeff 3 = -(ε^3) ∧
      (Cubic.read g Side.zero).val.coeff 3 ≠ 0 := by
  have o : scalar reduce 1 = origin (Cubic.read frame Side.zero) := by
    rw [read_frame]
    change _ = origin (chart reduce m⁻¹)
    rw [chart_origin,map_inv,at_zero,inv_one]
  have h : Compatible mixed (potentials m m) :=
    (compatible_iff _ _).mpr (logarithmic_product m m).symm
  obtain ⟨⟨g,l⟩,⟨hg,ha,hb,_,ho⟩,_⟩ :=
    horizontal_lift reduce ℚ Ideal.Quotient.mk_surjective ⟨2,square_kernel⟩ frame 1 o h
  exact ⟨g,l,hg,ha,hb,cubic_forced _ _ (transition g) ho⟩

end Quartic

end
end GLC1.ProjectiveLine.NilFrames
