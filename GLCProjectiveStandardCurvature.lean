import GLCProjectiveStandardConnection
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# Curvature of ordinary connections on standard binary Proj

The universal relative derivation of StandardConnection lands in the
graded shift −2. This file checks the module exterior square on the chart
basis, then the sheaf exterior square by its universal property for
alternating maps. Separatedness extends vanishing to every open.

The degree-one extension uses dα ⊗ s − α ∧ ∇s. Its composite with the
given connection vanishes as a map of abelian sheaves. This requires no
choice of a horizontal frame or classification of the underlying bundle.
The argument works over any field. It makes no assertion about families
or a moduli functor.
-/

namespace GLCProjectiveGlobal.OnProj.Curvature
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped ZeroObject
open GLCAffineCartier.Regular GLCAffineCartier.Forms
open GLC1.ProjectiveLine TwoChart Cohomology
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option maxRecDepth 1600
set_option quotPrecheck false
variable {Z : Scheme.{u}} {k : Type u} [Field k]
local notation "P₀" => Standard.ProjLine k
local notation "Ω₁" => Shift.sheaf k (-2)
local notation "F₀" => (Standard.comparison k).hom

open Twist Equalizer Effective.ReverseDescent KaehlerDifferential Polynomial

/-- Reprove the chart generator using the public signed polynomial formula,
without widening the visibility of the older private helper. -/
theorem signed_chart_generator (s : Side.{u}) (U : (model k).Opens)
    (h : U ≤ (chartMap k s).opensRange) :
    Function.Bijective (fun r : Γ(model k, U) =>
      r • signedDifferential.app U (parameter s U h Polynomial.X)) := by
  let e := localCoord (normalize _ (chart_compatible k (-2))) s U h
  apply (Function.Bijective.of_comp_iff' e.bijective _).mp
  change Function.Bijective (e ∘ (fun r : Γ(model k, U) =>
    r • signedDifferential.app U (parameter s U h Polynomial.X)))
  simp only [Function.comp_def, map_smul, e, signed_polynomial, smul_eq_mul]
  cases s
  · simp only [Forms.frame, polynomialEquiv_D, derivative_X, map_one, mul_one]
    exact Function.bijective_id
  · simp only [Forms.frame, LinearEquiv.trans_apply, polynomialEquiv_D, derivative_X,
      LinearEquiv.neg_apply, map_neg, map_one, mul_neg, mul_one]
    exact neg_involutive.bijective

/-- On any subopen of either standard chart a differential of a coordinate
generates the universal line of relative one-forms. -/
theorem chart_generator (s : Side.{u}) (U : (P₀).Opens)
    (h : (U : Set P₀) ⊆ Set.range (ShiftProduct.chart k s).base) :
    ∃ t : Γ(P₀, U), Function.Bijective (fun r : Γ(P₀, U) => r • differential.app U t) := by
  have hv := (in_chart s U).mp h
  obtain ⟨t, ht⟩ := (rings (Standard.comparison k) U).2 (parameter s _ hv Polynomial.X)
  refine ⟨t, ?_⟩
  let e := (Shift.direct k (-2)).symm
  apply (Function.Bijective.of_comp_iff' (ShiftProduct.iso_bijective e U) _).mp
  have eq : e.hom.val.app (op U) ∘ (fun r : Γ(P₀, U) => r • differential.app U t) =
      (fun a : Γ(model k, F₀ ⁻¹ᵁ U) =>
        a • signedDifferential.app _ (parameter s _ hv Polynomial.X)) ∘ (F₀).app U := by
    funext r
    rw [Function.comp_apply, map_smul]
    change (F₀).app U r • (show Sec (Equalizer.sheaf k (-2)) (F₀ ⁻¹ᵁ U) from
      (Shift.direct k (-2)).inv.val.app (op U) (differential.app U t)) = _
    rw [derivative, ht]
    rfl
  rw [eq]
  exact (signed_chart_generator s _ hv).comp (rings (Standard.comparison k) U)

/-- The ordinary module exterior square on the chart basis, over the
actual section ring. -/
theorem chart_exterior (s : Side.{u}) (U : (P₀).Opens)
    (h : (U : Set P₀) ⊆ Set.range (ShiftProduct.chart k s).base) :
    Subsingleton (↥(⋀[Γ(P₀, U)]^2 (Sec Ω₁ U))) := by
  obtain ⟨t, ht⟩ := chart_generator s U h
  let R := Γ(P₀, U)
  let A := Sec Ω₁ U
  let B := ↥(⋀[R]^2 A)
  have e : (LinearMap.id : B →ₗ[R] B) = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    let ω := differential.app U t
    choose r hr using fun i => ht.2 (v i)
    have eq : v = fun i => r i • ω := funext fun i => (hr i).symm
    let b := exteriorPower.ιMulti R 2 (M := A)
    change b v = 0
    rw [eq]
    exact (b.toMultilinearMap.map_smul_univ r (fun _ => ω)).trans (by
      change _ • b (fun _ => ω) = 0
      rw [b.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide), smul_zero])
  have z (x : B) : x = 0 := DFunLike.congr_fun e x
  exact ⟨fun x y => (z x).trans (z y).symm⟩

/-- Sheaf exterior square, specified by the alternating universal
property against every module sheaf. -/
structure IsWedge {L W : Z.Modules} (b : Bilinear L L W) : Prop where
  alt : ∀ U x, b.app U x x = 0
  universal : ∀ (T : Z.Modules) (c : Bilinear L L T), (∀ U x, c.app U x x = 0) →
    ∃! f : W ⟶ T, ∀ U x y, f.val.app (op U) (b.app U x y) = c.app U x y

/-- Vanishing on every open by separatedness of the target sheaf.
No compatibility between taking sections and exterior powers is assumed. -/
theorem alternating_zero {T : (P₀).Modules} (b : Bilinear Ω₁ Ω₁ T)
    (h : ∀ U x, b.app U x x = 0) (U : (P₀).Opens) (x y : Sec Ω₁ U) :
    b.app U x y = 0 := by
  apply (ShiftProduct.patches (ShiftProduct.standard k)).detect (N := T) (U := U)
  rintro V i ⟨s, hs⟩
  rw [b.res, map_zero]
  obtain ⟨t, ht⟩ := chart_generator s V hs
  obtain ⟨a, ha⟩ := ht.2 ((Ω₁).val.map i.op x)
  obtain ⟨c, hc⟩ := ht.2 ((Ω₁).val.map i.op y)
  rw [← ha, ← hc, map_smul, (b.app V).map_smul, LinearMap.smul_apply, h, smul_zero, smul_zero]

def nullPair (L M W : Z.Modules) : Bilinear L M W where
  app _ := 0
  res _ _ _ := map_zero _

theorem zero_wedge : IsWedge (nullPair (Z := P₀) Ω₁ Ω₁ 0) where
  alt _ _ := rfl
  universal T c hc := by
    refine ⟨0, fun U x y => (alternating_zero c hc U x y).symm, ?_⟩
    exact fun f _ => (isZero_zero _).eq_of_src f _

theorem wedge_isZero {W : (P₀).Modules} {b : Bilinear Ω₁ Ω₁ W} (h : IsWedge b) : IsZero W := by
  apply (IsZero.iff_id_eq_zero _).mpr
  exact (h.universal W b h.alt).unique (fun _ _ _ => rfl)
    (fun U x y => (alternating_zero b h.alt U x y).symm)

theorem zero_section {T : Z.Modules} (h : IsZero T) (U : Z.Opens) (x : Sec T U) : x = 0 :=
  congrArg (fun f : T ⟶ T => f.val.app (op U) x) (h.eq_of_src (𝟙 _) 0)

theorem wedge_sections {W : (P₀).Modules} {b : Bilinear Ω₁ Ω₁ W} (h : IsWedge b)
    (U : (P₀).Opens) (x : Sec W U) : x = 0 := zero_section (wedge_isZero h) U x

theorem tensor_zero {L : Z.Modules} (h : IsZero L) (M : Z.Modules) :
    IsTensor (nullPair L M 0) := by
  intro G c
  refine ⟨0, ?_, fun f _ => (isZero_zero _).eq_of_src f _⟩
  intro U w x
  change (0 : Sec G U) = c.app U w x
  rw [zero_section h U w, map_zero, LinearMap.zero_apply]

theorem tensor_isZero {L M T : Z.Modules} (h : IsZero L)
    {b : Bilinear L M T} (hb : IsTensor b) : IsZero T := by
  apply (IsZero.iff_id_eq_zero _).mpr
  symm
  apply ShiftProduct.unique hb
  intro U w x
  change (0 : Sec T U) = b.app U w x
  rw [zero_section h U w, map_zero, LinearMap.zero_apply]

theorem additive_isZero {T : Z.Modules} (h : IsZero T) : IsZero (underlying T) :=
  (SheafOfModules.toSheaf Z.ringCatSheaf).map_isZero h

section
variable {W M N T : (Standard.ProjLine k).Modules}
variable {w : Bilinear (Shift.sheaf k (-2)) (Shift.sheaf k (-2)) W} {t : Bilinear W M T}

/-- The differential from one-forms to two-forms, including its graded
Leibniz rule and the condition that exact one-forms are closed. -/
def IsExteriorD (w : Bilinear Ω₁ Ω₁ W) (δ : underlying Ω₁ ⟶ underlying W) : Prop :=
  (∀ U r, δ.val.app (op U) (differential.app U r) = 0) ∧
  ∀ U (r : Γ(P₀, U)) (x : Sec Ω₁ U), δ.val.app (op U) (r • x) =
    w.app U (differential.app U r) x + r • (show Sec W U from δ.val.app (op U) x)

theorem exteriorD (hw : IsWedge w) : ∃! δ, IsExteriorD w δ := by
  have h := wedge_isZero hw
  refine ⟨0, ⟨fun _ _ => rfl, ?_⟩, fun δ _ => (additive_isZero h).eq_of_tgt δ 0⟩
  intro U r x
  exact (zero_section h U _).trans (zero_section h U _).symm

/-- Wedging a one-form with a form-valued section, characterized on
products. The order is α ∧ β for the input α and the tensor β ⊗ s. -/
def WedgeAction (w : Bilinear Ω₁ Ω₁ W) (b : Bilinear Ω₁ M N) (t : Bilinear W M T)
    (a : Bilinear Ω₁ N T) : Prop :=
  ∀ U α β x, a.app U α (b.app U β x) = t.app U (w.app U α β) x

theorem wedgeAction (hw : IsWedge w) (ht : IsTensor t) (b : Bilinear Ω₁ M N) :
    ∃! a, WedgeAction w b t a := by
  have h := tensor_isZero (wedge_isZero hw) ht
  refine ⟨nullPair _ _ _, fun U _ _ _ => (zero_section h U _).symm, ?_⟩
  rintro ⟨f, hf⟩ _
  have e : f = fun U => (0 : PairAt Ω₁ N T U) := by
    funext U
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact zero_section h U _
  subst f
  rfl

/-- The degree-one law for an exterior covariant derivative in the
forms-first convention. -/
def Extends (d : underlying M ⟶ underlying N) (b : Bilinear Ω₁ M N)
    (δ : underlying Ω₁ ⟶ underlying W) (t : Bilinear W M T)
    (a : Bilinear Ω₁ N T) (D : underlying N ⟶ underlying T) : Prop :=
  ∀ U α x, D.val.app (op U) (b.app U α x) =
    t.app U (δ.val.app (op U) α) x - a.app U α (d.val.app (op U) x)

/-- All choices of representing sheaves give a unique degree-one extension
and zero curvature. Both equations are equations of sheaf operators. -/
theorem extend (hw : IsWedge w) (ht : IsTensor t)
    (d : underlying M ⟶ underlying N) (b : Bilinear Ω₁ M N)
    (δ : underlying Ω₁ ⟶ underlying W) (a : Bilinear Ω₁ N T) :
    (∃! D, Extends d b δ t a D) ∧
    ∀ D, Extends d b δ t a D → d ≫ D = 0 := by
  have h := tensor_isZero (wedge_isZero hw) ht
  have hz := additive_isZero h
  refine ⟨⟨0, ?_, fun D _ => hz.eq_of_tgt D 0⟩, fun _ _ => hz.eq_of_tgt _ _⟩
  intro U α x
  exact (zero_section h U _).symm

/-- Start with the existing all-open Leibniz condition. Keep its actual
tensor pairing and verify the curvature calculation for every exterior
square and every tensor representing two-forms with coefficients. -/
theorem integrable {d : underlying M ⟶ underlying N} (h : Connection d) :
    ∃ b : Bilinear Ω₁ M N, IsTensor b ∧
      (∀ U (r : Γ(P₀, U)) (x : Sec M U), d.val.app (op U) (r • x) =
        b.app U (differential.app U r) x +
          r • (show Sec N U from d.val.app (op U) x)) ∧
      ∀ {W T : (P₀).Modules} {w : Bilinear Ω₁ Ω₁ W} {t : Bilinear W M T},
      IsWedge w → IsTensor t →
      ∃ δ a, IsExteriorD w δ ∧ WedgeAction w b t a ∧
        (∃! D, Extends d b δ t a D) ∧
        ∀ D, Extends d b δ t a D → d ≫ D = 0 := by
  obtain ⟨b, hb, hl⟩ := h
  refine ⟨b, hb, hl, ?_⟩
  intro W T w t hw ht
  obtain ⟨δ, hδ, _⟩ := exteriorD hw
  obtain ⟨a, ha, _⟩ := wedgeAction hw ht b
  exact ⟨δ, a, hδ, ha, extend hw ht d b δ a⟩

end

section
local notation "H" => overlap k
local notation "D" => differential.app (overlap k)

/-- Gauge change of the ordinary connection by the actual shift multiplier
on the standard intersection. -/
theorem gauge (n : ℤ) (r : Γ(P₀, H)) :
    factor k (-n) • D (factor k n * r) = D r + r • logarithmic k n := by
  rw [differential.mul, smul_add, smul_smul, smul_smul, factor_inverse, one_smul,
    logarithmic, smul_smul, mul_comm (factor k (-n)) r, add_comm]
  rfl

theorem gauge_nonconstant (a : k) :
    coordinate (factor k 1) ≠ LaurentPolynomial.C a := by
  rw [factor_eq]
  change LogClass.entry k 1 1 ≠ _
  rw [LogClass.entry_one]
  intro h
  have e := congrArg (fun p : LaurentPolynomial k => p 1) h
  simp only [LaurentPolynomial.T_apply, LaurentPolynomial.C_apply,
    if_pos rfl, if_neg (show (1 : ℤ) ≠ 0 by decide)] at e
  exact one_ne_zero e

/-- The sign can be checked before taking the Laurent coefficient or residue. -/
theorem inverse_sign : D (factor k (-1)) = -(factor k (-2) • D (factor k 1)) := by
  have one : D 1 = 0 := by
    have e := differential.mul H 1 1
    rw [one_mul, one_smul] at e
    exact (add_left_cancel (show D 1 + D 1 = D 1 + 0 from e.symm.trans (add_zero _).symm))
  have h := gauge 1 (factor k (-1))
  rw [mul_comm, factor_inverse, one, smul_zero, logarithmic, smul_smul] at h
  have m : factor k (-1) * factor k (-1) = factor k (-2) := by
    apply (coordinate (k := k)).injective
    rw [map_mul, factor_eq, factor_eq]
    exact (congrArg Units.val (LogClass.transition_add k (-1) (-1))).symm
  rw [m] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem log_nonzero (k : Type u) [Field k] : logarithmic k 1 ≠ 0 := by
  intro h
  have hz : coefficient (k := k) 0 = 0 := by
    have z := coefficient_smul (k := k) 0 0
    rwa [zero_smul, map_zero, zero_mul] at z
  have e := signed_residue (k := k) 1
  rw [h, hz, map_zero, map_zero, Int.cast_one] at e
  exact zero_ne_one e

end
end
end GLCProjectiveGlobal.OnProj.Curvature
