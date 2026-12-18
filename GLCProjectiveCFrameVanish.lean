import GLCProjectiveCFrameTransition
import GLCProjectiveInferGenerator
import GLCProjectiveInferScalar

/-! Global sections of the representing differential sheaf vanish. In dlog coordinates the two regular chart weights are disjoint even with cubic coefficients. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.CFrame
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart Cubic
open AFrame (LocallyLine leg leg_bijective leg_onto locally_pull)
variable {k : Type u} [Field k]
local notation "A" => (Base k)[X]
local notation "B" => LaurentPolynomial (Base k)

open KUniversal (extract extract_num bring_top)
open GLCAffineTildeHomUnique
open LaurentPolynomial (T)
open Effective (pr edge edge_num matched)
local notation "F₀" => glued (form (1 : Bˣ))
local notation "r" => boundary (form (1 : Bˣ))
local notation "M₀" => ModuleCat.of A A
local notation "M₁" => ModuleCat.of B B

theorem no_pair (a b : A) (h : (form (1 : Bˣ) Side.zero).val * Cubic.res (Base k) Side.zero a =
    (form (1 : Bˣ) Side.infinity).val * Cubic.res (Base k) Side.infinity b) :
    a = 0 ∧ b = 0 := by
  change T 1 * a.toLaurent = (1 : B) * T (-1) * LaurentPolynomial.invert b.toLaurent at h
  rw [one_mul, mul_comm (T 1),mul_comm (T (-1))] at h
  have g : (a,b) = ((0,0) : A × A) := by
    apply Weight.detect_forms (Base k)
    rw [Weight.forms_lr,show ((0,0) : A × A) = 0 from rfl,map_zero]
    exact sub_eq_zero.mpr h.symm
  exact ⟨congrArg Prod.fst g,congrArg Prod.snd g⟩

theorem form_zero (s : Sec (F₀) ⊤) : s = 0 := by
  have read_num (i : Side.{u}) :
      ∃ a : A, (pr r i).val.app (op ⊤) s = numerator M₀ ⊤ a := by
    obtain ⟨a,e⟩ := (AFrame.poly_bij A).2 (extract («R» := A) ⊤ ((pr r i).val.app (op ⊤) s))
    exact ⟨a,(extract («R» := A) ⊤).injective (e.symm.trans (extract_num («R» := A) ⊤ a).symm)⟩
  have H (i : Side.{u}) (a : A) :
      (r i).val.app (op ⊤) (numerator M₀ ⊤ a) =
        numerator M₁ ⊤ ((form (1 : Bˣ) i).val * Cubic.res (Base k) i a) :=
    bring_top (chart (Base k) i) (opening (Base k) i) (common (Base k)) (route (Base k) i)
      (edge (Cubic.res (Base k) i) (form (1 : Bˣ) i)) _ _ (edge_num _ _ _)
  obtain ⟨a,ha⟩ := read_num Side.zero
  obtain ⟨b,hb⟩ := read_num Side.infinity
  have h := matched r ⊤ s
  rw [ha,hb,H,H] at h
  have g := congrArg (extract («R» := B) ⊤) h
  rw [extract_num, extract_num] at g
  obtain ⟨ea,eb⟩ := no_pair a b ((AFrame.poly_bij B).1 g)
  have n : numerator M₀ ⊤ 0 = 0 := (extract («R» := A) ⊤).injective (by rw [extract_num,map_zero,map_zero])
  apply Effective.unique r ⊤
  intro i
  rw [map_zero]
  cases i
  · rw [ha,ea,n]
  · rw [hb,eb,n]

end
end GLC1.ProjectiveLine.CFrame
