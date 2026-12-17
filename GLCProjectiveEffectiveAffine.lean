import GLCProjectiveEffectiveFormula
import GLCProjectiveEffectiveEdge

/-! The boundary intertwines both chart connections on every open. The double commutator criterion extends the numerator calculation to arbitrary local fractions. -/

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
open RegularDR
variable {K R S : Type u} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (d : Derivation K R R) (e : Derivation K S S)
    (c : R) (b : S) (φ : R →+* S) (u v : Sˣ)

theorem affineSquare (h : ∀ a : R, v.val * φ (d a + c*a) = e (u.val * φ a) + b*(u.val * φ a))
    (U : (Spec (.of R)).Opens) (a : Sec (tilde (ModuleCat.of R R)) U) :
    (edge φ v).val.app (op U) ((localOp d c).app U a) =
      ((localOp e b).direct (Spec.map (CommRingCat.ofHom φ))).app U
        ((edge φ u).val.app (op U) a) := by
  have hn (m : R) : (edge φ v).val.app (op ⊤)
      ((localOp d c).app ⊤ (numerator (ModuleCat.of R R) ⊤ m)) =
      (localOp e b).app ⊤ ((edge φ u).val.app (op ⊤) (numerator (ModuleCat.of R R) ⊤ m)) := by
    rw [local_num, edge_num, edge_num, local_num, h]
  have he := @direct_order R _ S _ (tilde (ModuleCat.of S S)) (localOp e b) (Effective.order e b) φ
  exact @numerator_square R _ (ModuleCat.of R R) (localOp d c)
    ((push (Spec.map (CommRingCat.ofHom φ))).obj (tilde (ModuleCat.of S S)))
    ((localOp e b).direct (Spec.map (CommRingCat.ofHom φ))) (edge φ u) (edge φ v)
    (Effective.order d c) he hn U a

end
end GLC1.ProjectiveLine.Effective
