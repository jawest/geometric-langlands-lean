import GLCProjectiveEffectiveOperator

/-! Transfer a pair of restriction squares to the common direct image and retain the full chart Leibniz rule. -/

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

variable {Y T V : Scheme.{u}} (i : Side.{u} → (Y ⟶ V)) (p : Side.{u} → (T ⟶ Y))
    (l : T ⟶ V) (w : ∀ a, p a ≫ i a = l) {M : Y.Modules} {N : T.Modules}
    (a b : ∀ r, M ⟶ (push (p r)).obj N) (d : Side.{u} → SectionOp M) (e : SectionOp N)

theorem transfer (h : ∀ r U x, (b r).val.app (op U) ((d r).app U x) =
    (e.direct (p r)).app U ((a r).val.app (op U) x)) :
    Covariant (F := fun r => (push (i r)).obj M) (G := (push l).obj N)
      (fun r => bring (i r) (p r) l (w r) (a r))
      (fun r => bring (i r) (p r) l (w r) (b r))
      (fun r => (d r).direct (i r)) (e.direct l) :=
  fun r => descend (i r) (p r) l (w r) (a r) (b r) (d r) e (h r)

section
variable {K R : Type u} [Field K] [CommRing R] [Algebra K R]
    (j : Side.{u} → (Spec (.of R) ⟶ V)) (δ : Side.{u} → Derivation K R R) (c : Side.{u} → R)
    {G : V.Modules} (r s : ∀ n, (push (j n)).obj (tilde (ModuleCat.of R R)) ⟶ G)
    (f : SectionOp G)
local notation "M₀" => tilde (ModuleCat.of R R)
local notation "ops" => (fun n => SectionOp.direct (localOp (δ n) (c n)) (j n))

def Rule (h : Covariant r s ops f) : Prop :=
  ∀ (n : Side.{u}) (U : V.Opens) (a : Γ(V,U)) (x : Sec (pairs r) U),
    (pr s n).val.app (op U) (operation r s ops f h U (a • x)) =
      scalarD (δ n) (j n ⁻¹ᵁ U) ((j n).app U a) •
        (show Sec M₀ (j n ⁻¹ᵁ U) from (pr r n).val.app (op U) x) +
      (j n).app U a • (show Sec M₀ (j n ⁻¹ᵁ U) from
        (pr s n).val.app (op U) (operation r s ops f h U x))

theorem rule (h : Covariant r s ops f) : Rule j δ c r s f h :=
  fun n U => projected (j n) (δ n) (c n) (pr r n) (pr s n) U
    (operation r s ops f h U) (fun x => operation_chart r s ops f h U x n)

end

end
end GLC1.ProjectiveLine.Effective
