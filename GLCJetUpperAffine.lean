import GLCJetUpperSupport

/-! The two unequal affine pullbacks and the reduction and section on the first. -/
namespace GLCJet.Upper
open DualNumber GLCJet.Incidence GLCJet.LineSlTwo.Gr
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 2400
variable (k : Type u) [Field k]
local notation "D" => k[ε]
local notation "P" => Polynomial k
local notation "S" => (MvPolynomial (Fin 3) k ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
local notation "sp" A:max => Spec (CommRingCat.of A)
local notation "Q" => patchRing k
-- Use the same ring and semiring projections for polynomials over the dual numbers.
attribute [local instance 2000] CommRing.toRing Ring.toSemiring

theorem red_plane : (red k).comp (planeMap k) = erase k := by
  apply plane_ext
  · intro a
    rw [RingHom.comp_apply,plane_c,red_coeff,Infiber.reduce_scalar]
    exact (erase_C k _).symm
  · rw [RingHom.comp_apply,plane_x,red_X]
    exact (erase_C k _).symm
  · rw [RingHom.comp_apply,plane_t,red_eta,erase_t]

theorem section_plane : (atZero k).comp (planeMap k) = (firstChart k).toRingHom := by
  apply plane_ext
  · intro a
    rw [RingHom.comp_apply,plane_c,atZero_coeff]
    exact ((firstChart k).commutes a).symm
  · rw [RingHom.comp_apply,plane_x,atZero_X]
    change 0 = Polynomial.eval₂ (Polynomial.aeval (0 : D)).toRingHom ε (Polynomial.C Polynomial.X)
    rw [Polynomial.eval₂_C]
    exact (Polynomial.aeval_X _).symm
  · rw [RingHom.comp_apply,plane_t,eta,atZero_coeff]
    exact (Polynomial.eval₂_X (Polynomial.aeval (0 : D)).toRingHom ε).symm

variable [CharZero k]

theorem north_pushout : IsPushout
    (CommRingCat.ofHom (north k).toRingHom) (CommRingCat.ofHom (Infiber.upperPoint k).toRingHom)
    (CommRingCat.ofHom (planeMap k)) (CommRingCat.ofHom (coeff k)) := by
  have eq := congrArg CommRingCat.ofHom (north_eq k)
  rw [CommRingCat.ofHom_comp,CommRingCat.ofHom_comp] at eq
  let recMap (s : PushoutCocone (CommRingCat.ofHom (north k).toRingHom)
      (CommRingCat.ofHom (Infiber.upperPoint k).toRingHom)) :=
    descend k s.inr.hom (s.inl.hom (x k)) (north_forced k s.inl.hom s.inr.hom
      (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition))).2
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk eq
    (fun s => CommRingCat.ofHom (recMap s)) ?_ ?_ ?_)
  · intro s
    have h : ∀ a : S, s.inl.hom (north k a) = s.inr.hom (Infiber.upperPoint k a) :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition)
    apply CommRingCat.hom_ext
    change (recMap s).comp (planeMap k) = s.inl.hom
    dsimp only [recMap]
    apply plane_ext
    · intro a
      have e := h (algebraMap k S a)
      rw [AlgHom.commutes,AlgHom.commutes] at e
      rw [RingHom.comp_apply,plane_c,descend_coeff]
      exact e.symm
    · rw [RingHom.comp_apply,plane_x,descend_X]
    · rw [RingHom.comp_apply,plane_t,eta,descend_coeff]
      exact (north_forced k _ _ h).1.symm
  · intro s
    apply CommRingCat.hom_ext
    change (recMap s).comp (coeff k) = s.inr.hom
    apply RingHom.ext
    intro a
    dsimp only [recMap]
    rw [RingHom.comp_apply,descend_coeff]
  · intro s m hm hn
    apply CommRingCat.hom_ext
    change m.hom = recMap s
    dsimp only [recMap]
    apply patch_ext
    · intro a
      rw [descend_coeff]
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hn) a
    · rw [descend_X,← plane_x]
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hm) (x k)

theorem south_eq :
    (erase k).comp (south k).toRingHom =
      (Infiber.scalar k).comp (Infiber.upperPoint k).toRingHom := by
  have h : (erase k).comp (south k).toRingHom = (erase k).comp (north k).toRingHom :=
    (erase_chart k true).trans (erase_chart k false).symm
  have e : (red k).comp (coeff k) = Infiber.scalar k := RingHom.ext (red_coeff k)
  rw [h,← red_plane,← e]
  exact congrArg (red k).comp (north_eq k)

theorem south_forced {W : Type v} [CommRing W] (f : T →+* W) (g : D →+* W)
    (h : ∀ z : S, f (south k z) = g (Infiber.upperPoint k z)) :
    f (t k) = 0 ∧ g ε = 0 := by
  obtain ⟨a,b,_⟩ := upper_coords k
  have ht := h (fC k)
  rw [south_f,b,map_zero] at ht
  refine ⟨ht,?_⟩
  rw [← a,← h,south_e,map_mul,ht,mul_zero]

theorem south_pushout : IsPushout
    (CommRingCat.ofHom (south k).toRingHom) (CommRingCat.ofHom (Infiber.upperPoint k).toRingHom)
    (CommRingCat.ofHom (erase k)) (CommRingCat.ofHom (Infiber.scalar k)) := by
  have eq := congrArg CommRingCat.ofHom (south_eq k)
  rw [CommRingCat.ofHom_comp,CommRingCat.ofHom_comp] at eq
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk eq
    (fun s => CommRingCat.ofHom (s.inl.hom.comp Polynomial.C)) ?_ ?_ ?_)
  · intro s
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro a
      change s.inl.hom (Polynomial.C (erase k (Polynomial.C a))) = _
      rw [erase_C]
    · have ht := (south_forced k s.inl.hom s.inr.hom
        (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition))).1
      change s.inl.hom (Polynomial.C (erase k (t k))) = s.inl.hom (t k)
      rw [erase_t,map_zero,map_zero,ht]
  · intro s
    have h : ∀ z : S, s.inl.hom (south k z) = s.inr.hom (Infiber.upperPoint k z) :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition)
    have hz := (south_forced k s.inl.hom s.inr.hom h).2
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    have e := h (algebraMap k S (Incidence.reduce k z))
    rw [AlgHom.commutes,AlgHom.commutes,Infiber.factors k s.inr.hom hz z] at e
    exact e
  · intro s m hm _
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hm) (Polynomial.C a)
    change m.hom (erase k (Polynomial.C a)) = s.inl.hom (Polynomial.C a) at h
    rw [erase_C] at h
    exact h

def thin : sp P ⟶ sp Q := Spec.map (CommRingCat.ofHom (red k))
def thickIn : sp Q ⟶ sp T := Spec.map (CommRingCat.ofHom (planeMap k))
def thickBase : sp Q ⟶ sp D := Spec.map (CommRingCat.ofHom (coeff k))

theorem north_pull : IsPullback (thickIn k) (thickBase k) (localMap k false)
    (Infiber.upperMap k) := isPullback_Spec_map_isPushout _ _ _ _ (north_pushout k)

theorem south_pull : IsPullback (zeroIn k) (Infiber.base k true) (localMap k true)
    (Infiber.upperMap k) := by
  rw [Infiber.base,basePoint,Infiber.closed,← Spec.map_comp,← CommRingCat.ofHom_comp]
  exact isPullback_Spec_map_isPushout _ _ _ _ (south_pushout k)

end
end GLCJet.Upper
