import GLCProjectiveAFrameGlobal
import GLCProjectiveKLineRealize

open CategoryTheory Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Infer
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective Cartier.Direct
variable {k : Type u} [Field k]
local notation "𝒪" X => SheafOfModules.unit (Scheme.ringCatSheaf X)

open GLCAffineTildeHomUnique KUniversal
open LaurentPolynomial (T)
local notation "A" => DualNumber k[X]
local notation "B" => DualNumber (LaurentPolynomial k)
local notation "M₀" => ModuleCat.of A A
local notation "M₁" => ModuleCat.of B B

theorem no_pair (a b : k[X]) (h : a.toLaurent = T (-2) * LaurentPolynomial.invert b.toLaurent) :
    a = 0 ∧ b = 0 := by
  have e : (a,b) ∈ matching k (-2) := (mem_matching _ _).mpr (h.trans (mul_comm _ _))
  rw [matching_negative (k := k) (z := -2) (by decide), Submodule.mem_bot] at e
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

variable {l : Bool} (x : Line k .geometric l)

theorem no_dual (a b : A) (h : (formUnit x Side.zero).val * Effective.res k Side.zero a =
    (formUnit x Side.infinity).val * Effective.res k Side.infinity b) :
    a = 0 ∧ b = 0 := by
  have e := congrArg TrivSqZeroExt.fst h
  change 1 * a.fst.toLaurent = T (-2) * LaurentPolynomial.invert b.fst.toLaurent at e
  rw [one_mul] at e
  obtain ⟨ha,hb⟩ := no_pair _ _ e
  have f := congrArg TrivSqZeroExt.snd h
  change (1 : LaurentPolynomial k) • a.snd.toLaurent +
      MulOpposite.op a.fst.toLaurent • (transition k x.data).val.snd =
    (T (-2) : LaurentPolynomial k) • LaurentPolynomial.invert b.snd.toLaurent +
      MulOpposite.op (LaurentPolynomial.invert b.fst.toLaurent) • (0 : LaurentPolynomial k) at f
  rw [ha, map_zero, MulOpposite.op_zero, zero_smul, smul_zero, add_zero, add_zero,
    one_smul, smul_eq_mul] at f
  obtain ⟨ha',hb'⟩ := no_pair _ _ f
  exact ⟨TrivSqZeroExt.ext ha ha',TrivSqZeroExt.ext hb hb'⟩

local notation "r" => Effective.boundary k (formUnit x)

theorem form_zero (s : Sec (sectionsForms x) ⊤) : s = 0 := by
  have read_num (i : Side.{u}) :
      ∃ a : A, (pr r i).val.app (op ⊤) s = numerator M₀ ⊤ a := by
    obtain ⟨a,e⟩ := (AFrame.poly_bij A).2 (extract (R := A) ⊤ ((pr r i).val.app (op ⊤) s))
    exact ⟨a,(extract (R := A) ⊤).injective (e.symm.trans (extract_num (R := A) ⊤ a).symm)⟩
  have H (i : Side.{u}) (a : A) :
      (r i).val.app (op ⊤) (numerator M₀ ⊤ a) =
        numerator M₁ ⊤ ((formUnit x i).val * Effective.res k i a) :=
    bring_top (chart k i) (opening k i) (common k) (route k i)
      (edge (Effective.res k i) (formUnit x i)) _ _ (edge_num _ _ _)
  obtain ⟨a,ha⟩ := read_num Side.zero
  obtain ⟨b,hb⟩ := read_num Side.infinity
  have h := matched r ⊤ s
  rw [ha,hb,H,H] at h
  have g := congrArg (extract (R := B) ⊤) h
  rw [extract_num, extract_num] at g
  obtain ⟨ea,eb⟩ := no_dual x a b ((AFrame.poly_bij B).1 g)
  have n : numerator M₀ ⊤ 0 = 0 := (extract (R := A) ⊤).injective (by rw [extract_num,map_zero,map_zero])
  apply Effective.unique r ⊤
  intro i
  rw [map_zero]
  cases i
  · rw [ha,ea,n]
  · rw [hb,eb,n]

end
end GLC1.ProjectiveLine.Infer
