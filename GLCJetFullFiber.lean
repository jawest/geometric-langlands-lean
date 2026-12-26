import GLCJetFullVertex
namespace GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option maxRecDepth 2400
variable (k : Type u) [Field k] [CharZero k]
local notation "R" => MvPolynomial (Fin 3) k
local notation "S" => (R ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
local notation "A" => Localization.Away (eC k * fC k)
local notation "B" => Localization.Away (x k * t k)
local notation "V" => Localization.Away (t k)
local notation "sp" D:max => Spec (CommRingCat.of D)
local notation "L" => Localization.Away (x k)
local notation "P" => Polynomial k
open IsLocalization
local notation "D" => Localization.Away (Polynomial.X : P)
local notation "j" => algebraMap T L
local notation "i" => algebraMap P D

def restrictZero : L →+* D :=
  Away.lift (x k) (g := (i).comp (erase k)) (by
    rw [RingHom.comp_apply,x,erase_C]
    exact Away.algebraMap_isUnit _)

omit [CharZero k] in
theorem restrictZero_on (a : T) : restrictZero k (j a) = i (erase k a) :=
  Away.lift_eq _ _ _

def reciprocal : P →+* D := ((restrictZero k).comp (change k)).comp Polynomial.C

omit [CharZero k] in
theorem reciprocal_C (a : k) : reciprocal k (Polynomial.C a) = i (Polynomial.C a) := by
  change restrictZero k (change k (algebraMap k T a)) = _
  rw [change_c,restrictZero_on]
  exact congrArg (i) (erase_C k _)

omit [CharZero k] in
theorem reciprocal_X : i Polynomial.X * reciprocal k Polynomial.X = 1 := by
  change i Polynomial.X * restrictZero k (change k (x k)) = 1
  rw [change_x]
  have h := congrArg (restrictZero k) (xy k)
  rw [map_mul,restrictZero_on,show erase k (x k) = Polynomial.X from erase_C k _,map_one] at h
  exact h

omit [CharZero k] in
theorem zero_change : (reciprocal k).comp (erase k) = (restrictZero k).comp (change k) := by
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,erase_C]; rfl
  · change reciprocal k (erase k (t k)) = restrictZero k (change k (t k))
    rw [erase_t,map_zero,change_t,map_mul,restrictZero_on,erase_t,
      map_zero,mul_zero]

abbrev firstEdge := basicIn (Polynomial.X : P)
def secondEdge : sp D ⟶ sp P := Spec.map (CommRingCat.ofHom (reciprocal k))

omit [CharZero k] in
theorem zero_compatible :
    firstEdge k ≫ zeroIn k ≫ leg k false = secondEdge k ≫ zeroIn k ≫ leg k true := by
  have a : firstEdge k ≫ zeroIn k = Spec.map (CommRingCat.ofHom (restrictZero k)) ≫
      basicIn (x k) := by
    rw [firstEdge,basicIn,zeroIn,basicIn,← Spec.map_comp,← Spec.map_comp,
      ← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
    have e : (restrictZero k).comp (j) = (i).comp (erase k) := RingHom.ext (restrictZero_on k)
    rw [e]
  have b : secondEdge k ≫ zeroIn k = Spec.map (CommRingCat.ofHom (restrictZero k)) ≫
      otherEdge k := by
    rw [secondEdge,zeroIn,otherEdge,← Spec.map_comp,← Spec.map_comp,
      ← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp,zero_change]
  rw [← Category.assoc,← Category.assoc,a,b,Category.assoc,Category.assoc,(square k).w]

abbrev zeroLeg := liftLeg k (vertexIn k) (zeroIn k) (basePoint k) (vertex_chart k)

/-- The actual scheme fiber is the pushout of two zero sections along X Y = 1. -/
theorem zero_pushout :
    IsPushout (firstEdge k) (secondEdge k) (zeroLeg k false) (zeroLeg k true) := by
  refine fiber_glue k _ _ _ _ _ _ ?_ (zero_compatible k) ?_
  · intro p
    rw [firstEdge,basic_range,basic_range]
    change Polynomial.X ∉ p.asIdeal ↔ erase k (Polynomial.C Polynomial.X) ∉ p.asIdeal
    rw [erase_C]
  · rw [firstEdge,basicIn,basePoint,basePoint,secondEdge,← Spec.map_comp,← Spec.map_comp,
      ← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
    have e : (reciprocal k).comp (algebraMap k P) = (i).comp (algebraMap k P) :=
      RingHom.ext (reciprocal_C k)
    rw [e]

end
end GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
