import GLCEtaleDerivationExtension
import Mathlib.Tactic.Ring

namespace GLCJet.EtaleTensor
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 210000

variable {k T : Type u} [CommRing k] [CommRing T] [Algebra k T]

def derivationDifference (d e : Derivation k T T) : Derivation k T T :=
  Derivation.mk' (d.toLinearMap.comp e.toLinearMap - e.toLinearMap.comp d.toLinearMap) (by
    intro a b
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
      Derivation.leibniz, Algebra.id.smul_eq_mul,map_add]
    ring)

theorem derivationDifference_apply (d e : Derivation k T T) (x : T) :
    derivationDifference d e x = d (e x) - e (d x) := rfl

variable {A B : Type u} [CommRing A] [CommRing B]
variable [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
variable [Algebra.FormallyEtale A B]

def extendBaseDerivation (d : Derivation k A A) : Derivation k B B :=
  extendEtaleDerivation ((Algebra.ofId A B).toLinearMap.compDer d)

theorem extendBaseDerivation_apply (d : Derivation k A A) (a : A) :
    extendBaseDerivation (B := B) d (algebraMap A B a) = algebraMap A B (d a) := by
  unfold extendBaseDerivation
  rw [extendEtaleDerivation_apply]
  rfl

theorem extendBaseDerivations_commute (d e : Derivation k A A) (h : Function.Commute d e) :
    Function.Commute (extendBaseDerivation (B := B) d) (extendBaseDerivation (B := B) e) := by
  let d' := extendBaseDerivation (B := B) d
  let e' := extendBaseDerivation (B := B) e
  have hd : derivationDifference d' e' = 0 := by
    apply etaleDerivation_ext (A := A)
    intro a
    change derivationDifference (extendBaseDerivation d) (extendBaseDerivation e)
      (algebraMap A B a) = 0
    simp only [derivationDifference_apply,extendBaseDerivation_apply]
    rw [h a, sub_self]
  intro x
  apply sub_eq_zero.mp
  exact DFunLike.congr_fun hd x

end
end GLCJet.EtaleTensor
