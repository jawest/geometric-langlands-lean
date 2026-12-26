import GLCJetInfiberResidue
import GLCJetFullVertex

/-! The two actual affine pushouts over the diagonal dual-number point. -/
namespace GLCJet.Infiber
open DualNumber GLCJet.Incidence GLCJet.LineSlTwo.Gr
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option maxRecDepth 2400
variable (k : Type u) [Field k] [CharZero k]
local notation "D" => k[ε]
local notation "P" => Polynomial k
local notation "S" => (MvPolynomial (Fin 3) k ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
local notation "sp" A:max => Spec (CommRingCat.of A)

theorem reduce_point :
    (Incidence.reduce k).comp (diagonalPoint k).toRingHom = aug k := by
  obtain ⟨he,hf,hh⟩ := diag_coordinates k
  apply cone_ext
  · intro c
    change Incidence.reduce k (diagonalPoint k (algebraMap k S c)) = _
    rw [AlgHom.commutes,reduce_scalar,aug_C]
  · change Incidence.reduce k (diagonalPoint k (eC k)) = _
    rw [he,map_zero,(aug_zero k).1]
  · change Incidence.reduce k (diagonalPoint k (fC k)) = _
    rw [hf,map_zero,(aug_zero k).2.1]
  · change Incidence.reduce k (diagonalPoint k (hC k)) = _
    rw [hh,map_mul,show Incidence.reduce k ε = 0 from rfl,mul_zero,(aug_zero k).2.2]

def scalar : D →+* P := (algebraMap k P).comp (Incidence.reduce k)

theorem chart_square (b : Bool) :
    (erase k).comp (chart k b).toRingHom =
      (scalar k).comp (diagonalPoint k).toRingHom := by
  rw [erase_chart,← reduce_point]
  rfl

/-- Universal against all commutative rings in the given universe. -/
theorem chart_pushout (b : Bool) : IsPushout
    (CommRingCat.ofHom (chart k b).toRingHom) (CommRingCat.ofHom (diagonalPoint k).toRingHom)
    (CommRingCat.ofHom (erase k)) (CommRingCat.ofHom (scalar k)) := by
  have eq := congrArg CommRingCat.ofHom (chart_square k b)
  rw [CommRingCat.ofHom_comp,CommRingCat.ofHom_comp] at eq
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk eq
    (fun s => CommRingCat.ofHom (s.inl.hom.comp Polynomial.C)) ?_ ?_ ?_)
  · intro s
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro a
      change s.inl.hom (Polynomial.C (erase k (Polynomial.C a))) = _
      rw [erase_C]
    · have ht := (forced k b s.inl.hom s.inr.hom
        (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition))).1
      change s.inl.hom (Polynomial.C (erase k (t k))) = s.inl.hom (t k)
      rw [erase_t,map_zero,map_zero,ht]
  · intro s
    have h : ∀ z : S, s.inl.hom (chart k b z) = s.inr.hom (diagonalPoint k z) :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition)
    have hz := (forced k b s.inl.hom s.inr.hom h).2
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    have e := h (algebraMap k S (Incidence.reduce k z))
    rw [AlgHom.commutes,AlgHom.commutes,factors k s.inr.hom hz z] at e
    exact e
  · intro s m hm _
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hm) (Polynomial.C a)
    change m.hom (erase k (Polynomial.C a)) = s.inl.hom (Polynomial.C a) at h
    rw [erase_C] at h
    exact h

def testMap : sp D ⟶ sp S := Spec.map (CommRingCat.ofHom (diagonalPoint k).toRingHom)
def closed : sp k ⟶ sp D := Spec.map (CommRingCat.ofHom (Incidence.reduce k))

theorem through_vertex : closed k ≫ testMap k = vertexIn k := by
  rw [closed,testMap,← Spec.map_comp,← CommRingCat.ofHom_comp,reduce_point]
  rfl

def base (b : Bool) : sp P ⟶ sp D := basePoint k b ≫ closed k

theorem chart_pullback (b : Bool) :
    IsPullback (zeroIn k) (base k b) (localMap k b) (testMap k) := by
  rw [base,basePoint,closed,← Spec.map_comp,← CommRingCat.ofHom_comp]
  exact isPullback_Spec_map_isPushout _ _ _ _ (chart_pushout k b)

end
end GLCJet.Infiber
