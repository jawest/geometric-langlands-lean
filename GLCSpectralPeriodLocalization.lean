import GLCSpectralPeriodicFree

/-!
# Ordinary localization at quasi-isomorphisms and the period arrow

The fraction functor witnesses distinctions in this explicit ordinary
category. A singleton value of this functor does not itself assert that
the corresponding object is zero in the category.
-/

open CategoryTheory DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable (k : Type u) [Field k]

theorem period_not_qis : ¬qis k (periodMap k) := by
  intro h
  have hg : gen k 0 ∈ piece k 0 := by simpa using gen_degree k 0
  obtain ⟨t,_,ht⟩ := h.2 0 (gen k 0) hg (d_gen k).1
    ⟨0,Submodule.zero_mem _,(map_zero _).trans (step_first k 1).symm⟩
  have e : proj k (d k t) = proj k (gen k 0) := congrArg (proj k) ht
  rw [(projection k).2.1,proj,coeff_gen] at e
  exact zero_ne_one e

def periodSystem : MorphismProperty (DG k) :=
  qis k ⊔ MorphismProperty.ofHoms (fun _ : Unit => periodMap k)

theorem periodic_inverts_system : (periodSystem k).IsInvertedBy (periodic k) := by
  intro X Y w h
  rcases h with h|h
  · exact periodic_inverts k w h
  · cases h
    exact periodic_period k

def dgZero (X Y : DG k) : X ⟶ Y :=
  ⟨0,fun _ _ _ => Submodule.zero_mem _,by simp,by simp⟩

theorem first_unitLift : firstIn k = unitLift k := by
  apply (unitCycles (resolved k)).injective
  apply Subtype.ext
  exact (lift_unit k).symm

universe v w
variable {D : Type v} [Category.{w} D] (L : DG k ⥤ D) [L.IsLocalization (periodSystem k)]

theorem period_iso : IsIso (L.map (periodMap k)) :=
  Localization.inverts L (periodSystem k) _ (Or.inr (MorphismProperty.ofHoms.mk ()))

/-- The image of the augmentation is isomorphic to its two-degree shift. -/
def pointPeriodIso : L.obj (point k 0) ≅ L.obj (point k 1) := by
  haveI : IsIso (L.map (augmentation k)) :=
    Localization.inverts L (periodSystem k) _ (Or.inl (augmentation_qis k))
  haveI : IsIso (L.map (shiftedAug k 1)) :=
    Localization.inverts L (periodSystem k) _ (Or.inl (shiftedAug_qis k 1))
  haveI := period_iso k L
  exact (asIso (L.map (augmentation k))).symm ≪≫ asIso (L.map (periodMap k)) ≪≫
    asIso (L.map (shiftedAug k 1))

theorem first_after_inversion :
    L.map (firstIn k) = L.map (dgZero k (regular k) (resolved k)) := by
  haveI := period_iso k L
  apply (cancel_mono (L.map (periodMap k))).mp
  rw [← L.map_comp,← L.map_comp]
  apply congrArg L.map
  apply Subtype.ext
  apply LinearMap.ext
  intro a
  exact (step_first k a).trans (map_zero (step k)).symm

theorem aug_after_inversion :
    L.map (regularAug k) = L.map (dgZero k (regular k) (point k 0)) := by
  rw [regularAug,← first_unitLift,L.map_comp,first_after_inversion,← L.map_comp]
  apply congrArg L.map
  apply Subtype.ext
  apply LinearMap.ext
  intro a
  exact map_zero (proj k)

def periodTest := Localization.lift (periodic k) (periodic_inverts_system k) L

def periodTestEquiv (X : DG k) : (periodTest k L).obj (L.obj X) ≃ fractions X :=
  ((Localization.fac (periodic k) (periodic_inverts_system k) L).app X).toEquiv

theorem point_distinct (X : DG k) (h : Subsingleton (fractions X)) :
    ¬Nonempty (L.obj (point k 0) ≅ L.obj X) := by
  rintro ⟨e⟩
  let d := (periodTestEquiv k L (point k 0)).symm.trans
    (((periodTest k L).mapIso e).toEquiv.trans (periodTestEquiv k L X))
  have : Subsingleton k := (periodicPoint k 0).subsingleton_congr.mp
    (d.subsingleton_congr.mpr h)
  exact zero_ne_one (Subsingleton.elim (0 : k) 1)

theorem period_contrast :
    (¬Nonempty (L.obj (point k 0) ≅ L.obj (regular k))) ∧
    (¬Nonempty (L.obj (point k 0) ≅ L.obj (periodCone k))) ∧
    ∀ i : ℤ, ¬Nonempty (L.obj (point k 0) ≅ L.obj (translated i (regular k))) :=
  ⟨point_distinct k L _ (split_fractions (regularSplit k)),
    point_distinct k L _ (periodic_cone k),
    fun i => point_distinct k L _ (periodic_free k i)⟩

theorem point_survives :
    L.map (𝟙 (point k 0)) ≠ L.map (dgZero k (point k 0) (point k 0)) := by
  intro h
  let e := Localization.fac (periodic k) (periodic_inverts_system k) L
  have he : (periodic k).map (𝟙 (point k 0)) =
      (periodic k).map (dgZero k (point k 0) (point k 0)) := by
    apply (cancel_epi (e.hom.app (point k 0))).mp
    rw [← e.hom.naturality,← e.hom.naturality,Functor.comp_map,Functor.comp_map,h]
  let f : resolved k ⟶ evenObj (0 : ℕ) (point k 0) :=
    ⟨proj k, by
      refine ⟨fun j x hx => (probe_point_degree k 0 0 j _).mpr
        (fun h => (projection k).2.2 j (by omega) x hx),(augmentation k).property.2⟩⟩
  let a := fraction (point k 0) 0 (Quotient.mk _ f)
  have h₀ : proj k (gen k 0) = 0 := congrArg (periodicPoint k 0) (congrFun he a)
  rw [proj,coeff_gen] at h₀
  exact one_ne_zero h₀

end
end GLCSpectral
