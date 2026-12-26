import GLCJetTorBundle
import GLCJetTorLaurent

/-! The pullback sheaves of the two pairs of actual Tor spans on the reduced line. -/
namespace GLCJet.Excess
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open GLC1.ProjectiveLine GLC1.ProjectiveLine.TwoChart GLC1.ProjectiveLine.Equalizer
open GLCSchemeModulePullback
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512
variable (k : Type u) [Field k]
local notation "P" => Polynomial k
local notation "A" => LaurentPolynomial k
local notation "B" => model k

variable (c : PairedLine k)
abbrev northPush := localPush k Side.zero c.northM
abbrev southPush := localPush k Side.infinity c.southM

def northBoundary : northPush k c ⟶ overlapPush k :=
  (localFrame k Side.zero c.n).hom ≫ fromZero k

def southBoundary : southPush k c ⟶ overlapPush k :=
  (localFrame k Side.infinity c.s).hom ≫ fromInfinity k (-1)

def spanSheaf : (B).Modules := pullback (northBoundary k c) (southBoundary k c)
def northLeg : spanSheaf k c ⟶ northPush k c := pullback.fst _ _
def southLeg : spanSheaf k c ⟶ southPush k c := pullback.snd _ _

def spanIso : spanSheaf k c ≅ sheaf k (-1) :=
  framePullback (localFrame k Side.zero c.n) (localFrame k Side.infinity c.s)
    (square k (-1))

theorem north_iso : (spanIso k c).hom ≫ left k (-1) =
    northLeg k c ≫ (localFrame k Side.zero c.n).hom := by
  unfold spanIso framePullback northLeg
  exact (square k (-1)).lift_fst _ _ _

theorem south_iso : (spanIso k c).hom ≫ right k (-1) =
    southLeg k c ≫ (localFrame k Side.infinity c.s).hom := by
  unfold spanIso framePullback southLeg
  exact (square k (-1)).lift_snd _ _ _

theorem glued_on (U : (B).Opens) (s : (northPush k c).val.obj (op U))
    (t : (southPush k c).val.obj (op U)) :
    (∃! x : (spanSheaf k c).val.obj (op U), (northLeg k c).val.app (op U) x = s ∧
      (southLeg k c).val.app (op U) x = t) ↔
      (northBoundary k c).val.app (op U) s = (southBoundary k c).val.app (op U) t :=
  lift_on_open _ _ (IsPullback.of_hasPullback (northBoundary k c) (southBoundary k c)) U s t

theorem respects_restrictions {U V : (B).Opens} (i : V ⟶ U)
    (s : (spanSheaf k c).val.obj (op U)) :
    (spanIso k c).hom.val.app (op V) ((spanSheaf k c).val.map i.op s) =
      (sheaf k (-1)).val.map i.op ((spanIso k c).hom.val.app (op U) s) :=
  PresheafOfModules.naturality_apply (spanIso k c).hom.val i.op s

variable [CharZero k]

def gluedTorPair : (B).Modules := spanSheaf k (signedLine k) ⨯ spanSheaf k (extraLine k)

def gluedPairIso : gluedTorPair k ≅ sheaf k (-1) ⨯ sheaf k (-1) :=
  prod.mapIso (spanIso k (signedLine k)) (spanIso k (extraLine k))

end
end GLCJet.Excess

/-! Read actual overlap sections in Laurent coordinates. -/
namespace GLCJet.Excess
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open GLC1.ProjectiveLine GLC1.ProjectiveLine.TwoChart GLC1.ProjectiveLine.Equalizer
open GLCSchemeModulePullback
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512
variable (k : Type u) [Field k]
local notation "P" => Polynomial k
local notation "A" => LaurentPolynomial k
local notation "B" => model k

variable (c : PairedLine k)
def ns (p : P) : (northPush k c).val.obj (op ⊤) :=
  localSection k Side.zero (M := c.northM) (c.n p)

def ss (p : P) : (southPush k c).val.obj (op ⊤) :=
  localSection k Side.infinity (M := c.southM) (c.s p)

def readSection (s : (overlapPush k).val.obj (op ⊤)) : A :=
  Twist.coeff k ((Twist.trivial (Twist.projection k Side.zero)).hom.val.app (op ⊤) s)

theorem north_read (p : P) :
    readSection k ((northBoundary k c).val.app (op ⊤) (ns k c p)) = p.toLaurent := by
  change readSection k ((fromZero k).val.app (op ⊤)
    ((localFrame k Side.zero c.n).hom.val.app (op ⊤)
      (localSection k Side.zero (M := c.northM) (c.n p)))) = _
  rw [on_frame,fromZero_polynomial,readSection,Twist.trivial_numerator]
  exact first_polynomial k p

theorem south_read (p : P) :
    readSection k ((southBoundary k c).val.app (op ⊤) (ss k c p)) =
      LaurentPolynomial.invert p.toLaurent * LaurentPolynomial.T (-1) := by
  change readSection k ((fromInfinity k (-1)).val.app (op ⊤)
    ((localFrame k Side.infinity c.s).hom.val.app (op ⊤)
      (localSection k Side.infinity (M := c.southM) (c.s p)))) = _
  rw [on_frame,fromInfinity_polynomial]
  exact Twist.change_numerator k (-1) p

theorem section_matching (p q : P) :
    (∃! x : (spanSheaf k c).val.obj (op ⊤),
      (northLeg k c).val.app (op ⊤) x = ns k c p ∧
      (southLeg k c).val.app (op ⊤) x = ss k c q) ↔
      p.toLaurent = LaurentPolynomial.invert q.toLaurent * LaurentPolynomial.T (-1) := by
  rw [glued_on]
  change (fromZero k).val.app (op ⊤) ((localFrame k Side.zero c.n).hom.val.app (op ⊤)
      (localSection k Side.zero (M := c.northM) (c.n p))) =
    (fromInfinity k (-1)).val.app (op ⊤) ((localFrame k Side.infinity c.s).hom.val.app (op ⊤)
      (localSection k Side.infinity (M := c.southM) (c.s q))) ↔ _
  rw [on_frame,on_frame,fromZero_polynomial,fromInfinity_polynomial]
  exact Twist.matching_iff k (-1) p q

end
end GLCJet.Excess
