import GLCProjectiveLineEqualizer
import GLCProjectiveLineMatching

/-!
# Global sections of the two-chart twist

Read the two components of a section in the regular affine frames.
The image consists of the matching pairs, with each pair lifted uniquely.
-/

open CategoryTheory Opposite Polynomial AlgebraicGeometry
set_option warningAsError true
set_option maxHeartbeats 600000

namespace GLC1.ProjectiveLine.Sections
noncomputable section
universe u
open Equalizer TwoChart

variable (k : Type u) [Field k] (z : ℤ)

def coordinate (i : Side.{u}) : (chartPush k i).val.obj (op ⊤) ≃+ k[X] :=
  Overlap.chart k[X]

theorem coordinate_polynomial (i : Side.{u}) (p : k[X]) :
    coordinate k i (polynomial k i p) = p := by
  have h : Overlap.frame (R := k[X]) ⊤ (polynomial k i p) =
      (Scheme.ΓSpecIso (.of k[X])).inv p := by
    change GLCAffineTildeUnit.sheafIso.hom.val.app (op (⊤ : (Spec (.of k[X])).Opens))
      (ModuleCat.Tilde.const (ModuleCat.of k[X] k[X]) p 1 ⊤ (fun _ _ => Submonoid.one_mem _)) = _
    rw [GLCAffineTildeUnit.sheafIso_fraction, Scheme.ΓSpecIso_inv]
    apply Subtype.eq
    funext y
    change IsLocalization.mk' (Localization.AtPrime y.1.asIdeal) p (1 : y.1.asIdeal.primeCompl) =
      algebraMap k[X] (Localization.AtPrime y.1.asIdeal) p
    exact IsLocalization.mk'_one _ _
  change (Scheme.ΓSpecIso (.of k[X])).hom (Overlap.frame (R := k[X]) ⊤ (polynomial k i p)) = _
  rw [h]
  exact (Scheme.ΓSpecIso (.of k[X])).inv_hom_id_apply p

def pair : (sheaf k z).val.obj (op ⊤) →+ k[X] × k[X] where
  toFun x := (coordinate k Side.zero ((left k z).val.app (op ⊤) x),
    coordinate k Side.infinity ((right k z).val.app (op ⊤) x))
  map_zero' := by simp
  map_add' x y := by simp

theorem pair_iff (x : (sheaf k z).val.obj (op ⊤)) (p q : k[X]) :
    pair k z x = (p, q) ↔
      (left k z).val.app (op ⊤) x = polynomial k Side.zero p ∧
      (right k z).val.app (op ⊤) x = polynomial k Side.infinity q := by
  have h (i : Side.{u}) (s : (chartPush k i).val.obj (op ⊤)) (r : k[X]) :
      coordinate k i s = r ↔ s = polynomial k i r := by
    exact (congrArg (fun v => coordinate k i s = v) (coordinate_polynomial k i r).symm).to_iff.trans
      (coordinate k i).injective.eq_iff
  change (coordinate k Side.zero ((left k z).val.app (op ⊤) x),
    coordinate k Side.infinity ((right k z).val.app (op ⊤) x)) = (p, q) ↔ _
  rw [Prod.mk.injEq, h, h]

theorem pair_mem (x : (sheaf k z).val.obj (op ⊤)) : pair k z x ∈ matching k z := by
  obtain ⟨p, q, hp⟩ : ∃ p q, (p, q) = pair k z x := ⟨_, _, rfl⟩
  rw [← hp, mem_matching, ← Twist.matching_iff, ← fromZero_polynomial,
    ← fromInfinity_polynomial]
  obtain ⟨h, h'⟩ := (pair_iff k z x p q).mp hp.symm
  rw [← h, ← h']
  exact compatible k z ⊤ x

def toMatching : (sheaf k z).val.obj (op ⊤) →+ matching k z :=
  (pair k z).codRestrict (matching k z).toAddSubmonoid (pair_mem k z)

theorem unique_lift (s : matching k z) : ∃! x, toMatching k z x = s := by
  obtain ⟨⟨p, q⟩, hs⟩ := s
  refine (existsUnique_congr (fun x => ?_)).mpr
    ((global_iff k z p q).mpr ((mem_matching _ _).mp hs))
  exact Subtype.ext_iff.trans (pair_iff k z x p q)

/-- The additive group of actual global sections in Laurent coordinates. -/
def globalEquiv : (sheaf k z).val.obj (op ⊤) ≃+ matching k z :=
  AddEquiv.ofBijective (toMatching k z)
    ⟨fun _ _ h => (unique_lift k z _).unique h rfl, fun s => (unique_lift k z s).exists⟩

theorem globalEquiv_symm (s : matching k z) :
    (left k z).val.app (op ⊤) ((globalEquiv k z).symm s) = polynomial k Side.zero s.val.1 ∧
    (right k z).val.app (op ⊤) ((globalEquiv k z).symm s) = polynomial k Side.infinity s.val.2 :=
  (pair_iff k z _ _ _).mp (congrArg Subtype.val ((globalEquiv k z).apply_symm_apply s))

/-- The polynomial obtained by restricting a global function to chart i. -/
def chartScalar (i : Side.{u}) (f : Γ(model k, ⊤)) : k[X] :=
  (Scheme.ΓSpecIso (.of k[X])).hom ((chartMap k i).app ⊤ f)

/-- The actual structure sheaf acts by the two chart restrictions. -/
theorem globalEquiv_smul (f : Γ(model k, ⊤)) (x : (sheaf k z).val.obj (op ⊤)) :
    (globalEquiv k z (f • x)).val =
      (chartScalar k Side.zero f * (globalEquiv k z x).val.1,
       chartScalar k Side.infinity f * (globalEquiv k z x).val.2) := by
  have h (i : Side.{u}) (a : sheaf k z ⟶ chartPush k i) :
      coordinate k i (a.val.app (op ⊤) (f • x)) =
        chartScalar k i f * coordinate k i (a.val.app (op ⊤) x) := by
    let c : (model k).ringCatSheaf.val.obj (op ⊤) := f
    refine (congrArg (coordinate k i) (map_smul (a.val.app (op ⊤)).hom c x)).trans ?_
    exact Overlap.chart_smul ((chartMap k i).app ⊤ f) (a.val.app (op ⊤) x)
  exact Prod.ext (h _ (left k z)) (h _ (right k z))

end
end GLC1.ProjectiveLine.Sections
