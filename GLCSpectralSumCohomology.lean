import GLCSpectralDirectSum
import GLCSpectralShift

/-!
# Degreewise cohomology of arbitrary direct sums

Construct the comparison using the actual inclusions. Component projections
prove injectivity. A cycle has finite support, so its class is a finite sum
of classes lifted from the individual terms.
-/

open CategoryTheory DualNumber
open scoped DirectSum
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
variable {k : Type u} [Field k] {X Y Z : DG k}

variable {I : Type u} [DecidableEq I] (F : I → DG k) (n : ℤ)

abbrev cohomSum := ⨁ i, Hdeg n (F i)

def cohomCompare : cohomSum F n →ₗ[k] Hdeg n (dgSum F) :=
  DirectSum.toModule k I _ (fun i => hdegMap n (dgIn F i))

theorem cohomCompare_leg (i : I) (x : Hdeg n (F i)) :
    cohomCompare F n (DirectSum.lof k I (fun a => Hdeg n (F a)) i x) =
      hdegMap n (dgIn F i) x :=
  DirectSum.toModule_lof k (φ := fun i => hdegMap n (dgIn F i)) i x

theorem cohomCompare_component (s : cohomSum F n) (i : I) :
    hdegMap n (dgOut F i) (cohomCompare F n s) = s i := by
  induction s using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]; rfl
  | add a b ha hb => rw [map_add, map_add, ha, hb]; rfl
  | of j x =>
    rw [← DirectSum.lof_eq_of k, cohomCompare_leg, DirectSum.lof_eq_of]
    obtain ⟨y,rfl⟩ := (Submodule.Quotient.mk_surjective (b0 _)) x
    by_cases e : j = i
    · subst j
      rw [DirectSum.of_eq_same]
      apply congrArg (Submodule.Quotient.mk (p := b0 (translated n (F i))))
      exact Subtype.ext (DirectSum.lof_apply k (M := fun a => (F a).V) i y.val)
    · rw [DirectSum.of_eq_of_ne (β := fun a => Hdeg n (F a)) j i _ e]
      change Submodule.Quotient.mk (p := b0 (translated n (F i)))
        (cycleMap ((translateFunctor n k).map (dgOut F i))
          (cycleMap ((translateFunctor n k).map (dgIn F j)) y)) = 0
      rw [← Submodule.Quotient.mk_zero (p := b0 (translated n (F i)))]
      apply congrArg (Submodule.Quotient.mk (p := b0 (translated n (F i))))
      exact Subtype.ext (DirectSum.of_eq_of_ne (β := fun a => (F a).V) j i y.val e)

theorem cohomCompare_bijective : Function.Bijective (cohomCompare F n) := by
  constructor
  · intro a b h
    apply DirectSum.ext
    intro i
    rw [← cohomCompare_component F n a, ← cohomCompare_component F n b, h]
  · classical
    intro c
    obtain ⟨x,rfl⟩ := (Submodule.Quotient.mk_surjective (b0 _)) c
    let y (i : I) : z0 (translated n (F i)) :=
      cycleMap ((translateFunctor n k).map (dgOut F i)) x
    let z (i : I) : z0 (translated n (dgSum F)) :=
      cycleMap ((translateFunctor n k).map (dgIn F i)) (y i)
    have hz : ∑ i ∈ x.val.support, z i = x := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact DFinsupp.sum_single
    refine ⟨∑ i ∈ x.val.support, DirectSum.lof k I (fun a => Hdeg n (F a)) i
      (Submodule.Quotient.mk (y i)), ?_⟩
    rw [map_sum]
    simp only [cohomCompare_leg]
    change ∑ i ∈ x.val.support, (b0 (translated n (dgSum F))).mkQ (z i) =
      (b0 (translated n (dgSum F))).mkQ x
    rw [← map_sum, hz]

def cohomSumEquiv : cohomSum F n ≃ₗ[k] Hdeg n (dgSum F) :=
  LinearEquiv.ofBijective (cohomCompare F n) (cohomCompare_bijective F n)

omit [DecidableEq I] in
theorem qis_of_hdeg (w : X ⟶ Y) (hw : ∀ j, Function.Bijective (hdegMap j w)) :
    qis k w := by
  constructor
  · intro j y hy hd
    let z : z0 (translated j Y) := ⟨y, (zdeg_iff j y).mpr ⟨hy,hd⟩⟩
    obtain ⟨a,ha⟩ := (hw j).2 (Submodule.Quotient.mk z)
    obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective (b0 _) a
    let t : z0 (translated j Y) := cycleMap ((translateFunctor j k).map w) b
    have e : z-t ∈ b0 (translated j Y) := (Submodule.Quotient.eq _).mp ha.symm
    obtain ⟨s,hs,he⟩ := (bdeg_iff _ _).mp e
    obtain ⟨hb,hb'⟩ := (zdeg_iff _ _).mp b.property
    exact ⟨b.val,hb,hb',s,hs,eq_sub_iff_add_eq.mp he⟩
  · rintro j x hx hd ⟨y,hy,he⟩
    let z : z0 (translated j X) := ⟨x, (zdeg_iff j x).mpr ⟨hx,hd⟩⟩
    apply (bdeg_iff j z).mp
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply (hw j).1
    rw [map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((bdeg_iff j (cycleMap ((translateFunctor j k).map w) z)).mpr ⟨y,hy,he⟩)

variable {G : I → DG k}

def dgSumMap (w : ∀ i, F i ⟶ G i) : dgSum F ⟶ dgSum G :=
  dgDesc F (fun i => w i ≫ dgIn G i)

theorem dgSumMap_square (w : ∀ i, F i ⟶ G i) (i : I) :
    dgIn F i ≫ dgSumMap F w = w i ≫ dgIn G i := dg_fac _ _ _

theorem cohomCompare_natural (w : ∀ i, F i ⟶ G i) (s : cohomSum F n) :
    hdegMap n (dgSumMap F w) (cohomCompare F n s) =
      cohomCompare G n (DirectSum.lmap (fun i => hdegMap n (w i)) s) := by
  induction s using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | of i x =>
    rw [← DirectSum.lof_eq_of k, DirectSum.lmap_lof, cohomCompare_leg, cohomCompare_leg]
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective (b0 _) x
    change hdegMap n (dgIn F i ≫ dgSumMap F w) (Submodule.Quotient.mk z) =
      hdegMap n (w i ≫ dgIn G i) (Submodule.Quotient.mk z)
    rw [dgSumMap_square]

theorem dgSum_qis (w : ∀ i, F i ⟶ G i) (hw : ∀ i, qis k (w i)) :
    qis k (dgSumMap F w) := by
  apply qis_of_hdeg
  intro j
  let e (i : I) : Hdeg j (F i) ≃ₗ[k] Hdeg j (G i) :=
    LinearEquiv.ofBijective (hdegMap j (w i))
      ((isIso_iff_bijective _).mp (hzero_inverts k _ (translate_qis j _ (hw i))))
  let E : cohomSum F j ≃ₗ[k] cohomSum G j := DFinsupp.mapRange.linearEquiv e
  have eq : (fun x => hdegMap j (dgSumMap F w) x) =
      (fun x => cohomSumEquiv G j (E ((cohomSumEquiv F j).symm x))) := by
    funext x
    obtain ⟨s,rfl⟩ := (cohomSumEquiv F j).surjective x
    rw [LinearEquiv.symm_apply_apply]
    exact cohomCompare_natural F j w s
  exact (congrArg Function.Bijective eq).mpr ((cohomSumEquiv G j).bijective.comp
    (E.bijective.comp (cohomSumEquiv F j).symm.bijective))

end
end GLCSpectral
