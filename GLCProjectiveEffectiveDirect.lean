import GLCProjectiveEffectiveMaps
import GLCProjectiveEffectiveScale

/-! A commuting square on the affine modules pushes forward to a commuting square between both boundaries. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Effective
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open Polynomial TwoChart InfLine Cartier.Direct
open LaurentPolynomial (T)

variable {S T V : Scheme.{u}} (i : Side.{u} → (T ⟶ V)) (p : Side.{u} → (S ⟶ T))
    (l : S ⟶ V) (w : ∀ n, p n ≫ i n = l) {M : T.Modules} {N : S.Modules}
    (a b : ∀ n, M ⟶ (push (p n)).obj N) (u : Side.{u} → (M ⟶ M)) (v : N ⟶ N)

theorem aligned_push (h : ∀ n, u n ≫ b n = a n ≫ (push (p n)).map v) :
    CompatibleMap (F := fun n => (push (i n)).obj M) (G := (push l).obj N)
      (fun n => bring _ _ _ (w n) (a n)) (fun n => bring _ _ _ (w n) (b n))
      (fun n => (push (i n)).map (u n)) ((push l).map v) :=
  ⟨fun n => bring_natural _ _ _ (w n) (a n) (b n) (u n) v (h n)⟩

def Exchanges {Y : Scheme.{u}} {F : Side.{u} → Y.Modules} (a : ∀ n, F n ⟶ F n)
    (d e : ∀ n, SectionOp (F n)) : Prop :=
  ∀ n U x, (a n).val.app (op U) ((d n).app U x) =
    (e n).app U ((a n).val.app (op U) x)

theorem direct_exchange (d e : Side.{u} → SectionOp M)
    (h : ∀ n U x, (u n).val.app (op U) ((d n).app U x) =
      (e n).app U ((u n).val.app (op U) x)) :
    Exchanges (F := fun n => (push (i n)).obj M) (fun n => (push (i n)).map (u n))
      (fun n => (d n).direct (i n)) (fun n => (e n).direct (i n)) :=
  fun n U => h n (i n ⁻¹ᵁ U)

end
end GLC1.ProjectiveLine.Effective
