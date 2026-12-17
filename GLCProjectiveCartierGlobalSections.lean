import GLCProjectiveCartierGlobalPower
import GLCProjectiveCartierGlobalDerivative

/-! The additive differential on the original two-chart sheaves.
Its definition uses section matching on every open of the source line. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cartier.Global
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
open TwoChart Direct Polynomial

private theorem bring_action {S T V : Scheme.{u}} (i : T ⟶ V) (j : S ⟶ T) (l : S ⟶ V)
    (w : j ≫ i = l) {M : T.Modules} {D : S.Modules}
    (a b : M ⟶ (push j).obj D) (L : SectionOp M) (E : SectionOp D)
    (h : ∀ U x, b.val.app (op U) (L.app U x) = (E.direct j).app U (a.val.app (op U) x))
    (U : V.Opens) (x : Sec ((push i).obj M) U) :
    (bring i j l w b).val.app (op U) ((L.direct i).app U x) =
      (E.direct l).app U ((bring i j l w a).val.app (op U) x) := by
  subst l
  exact h (i ⁻¹ᵁ U) x

theorem square_app {T : Scheme.{u}} {M N P Q : T.Modules} {f : M ⟶ N} {g : N ⟶ Q}
    {a : M ⟶ P} {b : P ⟶ Q} (e : f ≫ g = a ≫ b) (U : T.Opens) (x : Sec M U) :
    g.val.app (op U) (f.val.app (op U) x) = b.val.app (op U) (a.val.app (op U) x) :=
  congrArg (fun h : M ⟶ Q => h.val.app (op U) x) e

variable (k : Type u) [Field k] (p : ℕ)
local notation "L₀" => LaurentPolynomial k
local notation "W" => Spec (CommRingCat.of L₀)
local notation "A" => Spec (CommRingCat.of k[X])
local notation "Z" => model k
local notation "ι" i => chartMap k i
local notation "j" i => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (Forms.chartRing k i)))
local notation "l₀" => (j Side.zero) ≫ ι Side.zero
local notation "a₀" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (expand k p)))
local notation "b₀" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (stretch k p)))
variable [CharP k p] [NeZero p]
local notation "O₀" => downstairs k 1
local notation "Ω₁" => downstairs k X
local notation "δ" i => SectionOp.direct (onChart k p i) (ι i)

omit [CharP k p] [NeZero p] in
private theorem square (H : Direct.Data k) :
    IsPullback (H.proj Side.zero) (H.proj Side.infinity)
      (H.boundary Side.zero) (H.boundary Side.infinity) :=
  IsPullback.of_hasPullback (H.boundary Side.zero) (H.boundary Side.infinity)

omit [CharP k p] [NeZero p] in
private theorem match_app (H : Direct.Data k) (U : (Z).Opens) (x : Sec H.glued U) :
    (H.boundary Side.zero).val.app (op U) ((H.proj Side.zero).val.app (op U) x) =
      (H.boundary Side.infinity).val.app (op U) ((H.proj Side.infinity).val.app (op U) x) :=
  square_app H.match_res U x

omit [CharP k p] [NeZero p] in
theorem section_ext (H : Direct.Data k) (U : (Z).Opens) {x y : Sec H.glued U}
    (h : ∀ i, (H.proj i).val.app (op U) x = (H.proj i).val.app (op U) y) : x = y :=
  ((Equalizer.lift_on_open _ _ (square k H)
    U ((H.proj Side.zero).val.app (op U) y) ((H.proj Side.infinity).val.app (op U) y)).mpr
    (match_app k H U y)).unique ⟨h Side.zero, h Side.infinity⟩ ⟨rfl, rfl⟩

private theorem match_deriv (U : (Z).Opens) (x : Sec (O₀).glued U) :
    ∃! y : Sec (Ω₁).glued U, ∀ i, ((Ω₁).proj i).val.app (op U) y =
      (δ i).app U (((O₀).proj i).val.app (op U) x) := by
  have h (i : Side.{u}) :
      ((Ω₁).boundary i).val.app (op U) ((δ i).app U (((O₀).proj i).val.app (op U) x)) =
        ((onCommon k p).direct (l₀)).app U
          (((O₀).boundary i).val.app (op U) (((O₀).proj i).val.app (op U) x)) :=
    bring_action (ι i) (j i) (l₀) (common_chart k i) ((O₀).restrict i) ((Ω₁).restrict i)
      (onChart k p i) (onCommon k p) (onChart_res k p i) U (((O₀).proj i).val.app (op U) x)
  have e := (h Side.zero).trans ((congrArg (((onCommon k p).direct (l₀)).app U)
    (match_app k (O₀) U x)).trans (h Side.infinity).symm)
  obtain ⟨y, ⟨hl, hr⟩, hy⟩ := (Equalizer.lift_on_open _ _
    (square k (Ω₁))
    U ((δ Side.zero).app U (((O₀).proj Side.zero).val.app (op U) x))
      ((δ Side.infinity).app U (((O₀).proj Side.infinity).val.app (op U) x))).mpr e
  exact ⟨y, fun i => by cases i; exact hl; exact hr,
    fun z hz => hy z ⟨hz Side.zero, hz Side.infinity⟩⟩

def derivative (U : (Z).Opens) : Sec (O₀).glued U →+ Sec (Ω₁).glued U :=
  AddMonoidHom.mk' (fun x => (match_deriv k p U x).exists.choose) (by
    intro x y
    apply section_ext k (Ω₁)
    intro i
    rw [(match_deriv k p U (x + y)).exists.choose_spec i, map_add, map_add, map_add,
      (match_deriv k p U x).exists.choose_spec i, (match_deriv k p U y).exists.choose_spec i])

theorem derivative_chart (U : (Z).Opens) (x : Sec (O₀).glued U) (i : Side.{u}) :
    ((Ω₁).proj i).val.app (op U) (derivative k p U x) =
      (δ i).app U (((O₀).proj i).val.app (op U) x) :=
  (match_deriv k p U x).exists.choose_spec i

theorem derivative_res {U V : (Z).Opens} (d : V ⟶ U) (x : Sec (O₀).glued U) :
    derivative k p V ((O₀).glued.val.map d.op x) =
      (Ω₁).glued.val.map d.op (derivative k p U x) := by
  apply section_ext k (Ω₁)
  intro i
  rw [derivative_chart, PresheafOfModules.naturality_apply,
    PresheafOfModules.naturality_apply, derivative_chart]
  exact (δ i).res d (((O₀).proj i).val.app (op U) x)

end
end GLC1.ProjectiveLine.Cartier.Global
