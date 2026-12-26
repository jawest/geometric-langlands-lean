import GLCJetFullTest
import GLCProjectiveStandard

namespace GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option maxRecDepth 2400
open GLC1.ProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
set_option synthInstance.maxHeartbeats 120000
variable (k : Type u) [Field k]
local notation "P" => Polynomial k
local notation "D" => Localization.Away (Polynomial.X : P)
local notation "i₀" => algebraMap P D
local notation "sp" A:max => Spec (CommRingCat.of A)

/-- The actual degree-zero localization at T₀T₁ in the base coordinate X. -/
def jointAway : Standard.Joint k ≃+* D :=
  (Standard.laurent k).trans
    (IsLocalization.algEquiv (Submonoid.powers (Polynomial.X : P))
      (LaurentPolynomial k) D).toRingEquiv

theorem away_first (p : P) :
    jointAway k (Standard.first k (Standard.write k 0 p)) = i₀ p := by
  let a := IsLocalization.algEquiv (Submonoid.powers (Polynomial.X : P)) (LaurentPolynomial k) D
  change a (Standard.laurent k (Standard.first k (Standard.write k 0 p))) = _
  rw [Standard.laurent_first,Standard.read_write,← LaurentPolynomial.algebraMap_eq_toLaurent]
  exact a.commutes p

theorem first_ratio : jointAway k (Standard.first k (Standard.ratio k 0)) = i₀ Polynomial.X := by
  rw [← Standard.write_X,away_first]

theorem second_ratio :
    jointAway k (Standard.second k (Standard.ratio k 1)) = reciprocal k Polynomial.X := by
  apply (show IsUnit (i₀ Polynomial.X) from IsLocalization.Away.algebraMap_isUnit _).mul_right_inj.mp
  rw [reciprocal_X,← first_ratio,← map_mul,Standard.units,map_one]

theorem away_second (p : P) :
    jointAway k (Standard.second k (Standard.write k 1 p)) = reciprocal k p := by
  have h : ((jointAway k).toRingHom.comp (Standard.second k)).comp (Standard.write k 1) =
      reciprocal k := by
    apply Polynomial.ringHom_ext
    · intro c
      change jointAway k (Standard.second k (Standard.write k 1 (Polynomial.C c))) = _
      have e : Standard.second k (Standard.write k 1 (Polynomial.C c)) =
          Standard.first k (Standard.write k 0 (Polynomial.C c)) := by
        apply (Standard.laurent k).injective
        rw [Standard.laurent_second,Standard.laurent_first,Standard.read_write,Standard.read_write,
          Polynomial.toLaurent_C,LaurentPolynomial.invert_C]
      rw [e,away_first,reciprocal_C]
    · change jointAway k (Standard.second k (Standard.write k 1 Polynomial.X)) = _
      rw [Standard.write_X,second_ratio]
  exact DFunLike.congr_fun h p

def jointOpen : sp D ≅ (Overlap.punctured k).toScheme :=
  specEquiv (jointAway k) ≪≫ (Standard.jointIso k).symm

theorem joint_first : (jointOpen k).hom ≫ (Overlap.punctured k).ι = firstEdge k := by
  rw [← Standard.first_leg,jointOpen,Iso.trans_hom,Iso.symm_hom,Category.assoc,
    Iso.inv_hom_id_assoc]
  change Spec.map (CommRingCat.ofHom (jointAway k).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (Standard.first k)) ≫
    Spec.map (CommRingCat.ofHom (Standard.write k 0)) = _
  rw [← Category.assoc,← Spec.map_comp,← Spec.map_comp,
    ← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
  have h : ((jointAway k).toRingHom.comp (Standard.first k)).comp (Standard.write k 0) =
      i₀ := RingHom.ext (away_first k)
  rw [h]

theorem joint_second : (jointOpen k).hom ≫ (Overlap.inversion k).hom ≫
    (Overlap.punctured k).ι = secondEdge k := by
  rw [← Standard.second_leg,jointOpen,Iso.trans_hom,Iso.symm_hom,Category.assoc,
    Iso.inv_hom_id_assoc]
  change Spec.map (CommRingCat.ofHom (jointAway k).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (Standard.second k)) ≫
    Spec.map (CommRingCat.ofHom (Standard.write k 1)) = _
  rw [← Category.assoc,← Spec.map_comp,← Spec.map_comp,
    ← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
  have h : ((jointAway k).toRingHom.comp (Standard.second k)).comp (Standard.write k 1) =
      reciprocal k := RingHom.ext (away_second k)
  rw [h]; rfl

theorem proj_square : IsPullback (firstEdge k) (secondEdge k)
    (Standard.inclusion k 0) (Standard.inclusion k 1) := by
  apply (Standard.square k).of_iso (jointOpen k).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · rw [Iso.refl_hom,Category.comp_id,Iso.symm_hom,← joint_first,Iso.inv_hom_id_assoc]
  · rw [Iso.refl_hom,Category.comp_id,Iso.symm_hom,← joint_second,Iso.inv_hom_id_assoc]
  · simp
  · simp

end
end GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
