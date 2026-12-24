import GLCJetLocalUnits
import Mathlib.RingTheory.Localization.Away.Basic

open Algebra TensorProduct KaehlerDifferential
namespace GLCJet.LocalChart
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000
variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]
variable (n : ℕ)

abbrev Pair := A ⊗[k] A
abbrev ideal := KaehlerDifferential.ideal k A
abbrev Jets := Pair k A ⧸ ideal k A ^ (n+1)

def lower : A →ₐ[k] Pair k A := Algebra.TensorProduct.includeLeft
def upper : A →ₐ[k] Pair k A := Algebra.TensorProduct.includeRight

def q : Pair k A →ₐ[k] Jets k A n := Ideal.Quotient.mkₐ k _
def left : A →ₐ[k] Jets k A n := (q k A n).comp (lower k A)
def right : A →ₐ[k] Jets k A n := (q k A n).comp (upper k A)

variable (s : A)
abbrev Base := Localization.Away s
abbrev LeftLoc := Localization.Away (left k A n s)
abbrev BaseJets := Jets k (Base A s) n

def onBase : A →ₐ[k] Base A s := IsScalarTower.toAlgHom k A _
def onSource : Jets k A n →ₐ[k] LeftLoc k A n s := IsScalarTower.toAlgHom k (Jets k A n) _

def toPair : Pair k A →ₐ[k] Pair k (Base A s) :=
  Algebra.TensorProduct.map (onBase k A s) (onBase k A s)

theorem map_diagonal :
    Ideal.map (toPair k A s).toRingHom (ideal k A) ≤ ideal k (Base A s) := by
  apply Ideal.map_le_iff_le_comap.mpr
  rw [show ideal k A = _ from (KaehlerDifferential.span_range_eq_ideal k A).symm, Ideal.span_le]
  rintro _ ⟨a,rfl⟩
  change (toPair k A s) ((1 : A) ⊗ₜ[k] a - a ⊗ₜ[k] (1 : A)) ∈ ideal k (Base A s)
  rw [map_sub, toPair, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one]
  exact KaehlerDifferential.one_smul_sub_smul_one_mem_ideal k (onBase k A s a)

def toBaseJets : Jets k A n →ₐ[k] BaseJets k A n s :=
  Ideal.quotientMapₐ (I := ideal k A ^ (n+1)) (ideal k (Base A s) ^ (n+1)) (toPair k A s) <|
    Ideal.map_le_iff_le_comap.mp <| by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (map_diagonal k A s) _

theorem toBaseJets_q (a : Pair k A) :
    toBaseJets k A n s (q k A n a) = q k (Base A s) n (toPair k A s a) := rfl

theorem toBaseJets_left (a : A) :
    toBaseJets k A n s (left k A n a) = left k (Base A s) n (onBase k A s a) := by
  change toBaseJets k A n s (q k A n (a ⊗ₜ[k] (1 : A))) = _
  rw [toBaseJets_q, toPair, Algebra.TensorProduct.map_tmul, map_one]
  rfl

theorem toBaseJets_right (a : A) :
    toBaseJets k A n s (right k A n a) = right k (Base A s) n (onBase k A s a) := by
  change toBaseJets k A n s (q k A n ((1 : A) ⊗ₜ[k] a)) = _
  rw [toBaseJets_q, toPair, Algebra.TensorProduct.map_tmul, map_one]
  rfl

theorem toBaseJets_inverts :
    IsUnit (toBaseJets k A n s (left k A n s)) := by
  rw [toBaseJets_left]
  exact IsUnit.map (left k (Base A s) n) (IsLocalization.Away.algebraMap_isUnit s)

def forward : LeftLoc k A n s →+* BaseJets k A n s :=
  IsLocalization.Away.lift (left k A n s) (toBaseJets_inverts k A n s)

theorem forward_source (x : Jets k A n) :
    forward k A n s (onSource k A n s x) = toBaseJets k A n s x :=
  IsLocalization.Away.lift_eq _ _ _

end
end GLCJet.LocalChart
