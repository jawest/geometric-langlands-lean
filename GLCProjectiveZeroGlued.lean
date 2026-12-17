import GLCProjectiveZeroChart
import GLCProjectiveCartierGlobalSections

/-! Glue the signed derivatives of matching chart sections on each open. The chart equations determine the glued section and imply restriction compatibility. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.RegularDR
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open AlgebraicGeometry ModuleCat GLCSchemeModulePullback GLCAffineCartier.Regular
open Cartier TwoChart Cartier.Direct Polynomial

private theorem bring_action {S T V : Scheme.{u}} (i : T ⟶ V) (j : S ⟶ T) (l : S ⟶ V)
    (w : j ≫ i = l) {M : T.Modules} {D : S.Modules}
    (a b : M ⟶ (push j).obj D) (L : SectionOp M) (E : SectionOp D)
    (h : ∀ U x, b.val.app (op U) (L.app U x) = (E.direct j).app U (a.val.app (op U) x))
    (U : V.Opens) (x : Sec ((push i).obj M) U) :
    (bring i j l w b).val.app (op U) ((L.direct i).app U x) =
      (E.direct l).app U ((bring i j l w a).val.app (op U) x) := by
  subst l
  exact h (i ⁻¹ᵁ U) x

variable (k : Type u) [Field k]
local notation "L₀" => LaurentPolynomial k
local notation "A" => Spec (CommRingCat.of k[X])
local notation "Z" => model k
local notation "ι" i => chartMap k i
local notation "j" i => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (Forms.chartRing k i)))
local notation "l₀" => (j Side.zero) ≫ ι Side.zero
local notation "O₀" => downstairs k 1
local notation "Ω₁" => downstairs k X
local notation "δ" i => SectionOp.direct (onChart k i) (ι i)

private theorem match_deriv (U : (Z).Opens) (x : Sec (O₀).glued U) :
    ∃! y : Sec (Ω₁).glued U, ∀ i, ((Ω₁).proj i).val.app (op U) y =
      (δ i).app U (((O₀).proj i).val.app (op U) x) := by
  have h (i : Side.{u}) :
      ((Ω₁).boundary i).val.app (op U) ((δ i).app U (((O₀).proj i).val.app (op U) x)) =
        ((onCommon k).direct (l₀)).app U
          (((O₀).boundary i).val.app (op U) (((O₀).proj i).val.app (op U) x)) :=
    bring_action (ι i) (j i) (l₀) (Global.common_chart k i) ((O₀).restrict i) ((Ω₁).restrict i)
      (onChart k i) (onCommon k) (onChart_res k i) U (((O₀).proj i).val.app (op U) x)
  have e := (h Side.zero).trans ((congrArg (((onCommon k).direct (l₀)).app U)
    (Global.square_app (O₀).match_res U x)).trans (h Side.infinity).symm)
  obtain ⟨y, ⟨hl, hr⟩, hy⟩ := (Equalizer.lift_on_open _ _
    (IsPullback.of_hasPullback ((Ω₁).boundary Side.zero) ((Ω₁).boundary Side.infinity))
    U ((δ Side.zero).app U (((O₀).proj Side.zero).val.app (op U) x))
      ((δ Side.infinity).app U (((O₀).proj Side.infinity).val.app (op U) x))).mpr e
  exact ⟨y, fun i => by cases i; exact hl; exact hr,
    fun z hz => hy z ⟨hz Side.zero, hz Side.infinity⟩⟩

def derivative (U : (Z).Opens) : Sec (O₀).glued U →+ Sec (Ω₁).glued U :=
  AddMonoidHom.mk' (fun x => (match_deriv k U x).exists.choose) (by
    intro x y
    apply Global.section_ext k (Ω₁)
    intro i
    rw [(match_deriv k U (x + y)).exists.choose_spec i, map_add, map_add, map_add,
      (match_deriv k U x).exists.choose_spec i, (match_deriv k U y).exists.choose_spec i])

theorem derivative_chart (U : (Z).Opens) (x : Sec (O₀).glued U) (i : Side.{u}) :
    ((Ω₁).proj i).val.app (op U) (derivative k U x) =
      (δ i).app U (((O₀).proj i).val.app (op U) x) :=
  (match_deriv k U x).exists.choose_spec i

theorem derivative_res {U V : (Z).Opens} (d : V ⟶ U) (x : Sec (O₀).glued U) :
    derivative k V ((O₀).glued.val.map d.op x) =
      (Ω₁).glued.val.map d.op (derivative k U x) := by
  apply Global.section_ext k (Ω₁)
  intro i
  rw [derivative_chart, PresheafOfModules.naturality_apply,
    PresheafOfModules.naturality_apply, derivative_chart]
  exact (δ i).res d (((O₀).proj i).val.app (op U) x)

end
end GLC1.ProjectiveLine.RegularDR
