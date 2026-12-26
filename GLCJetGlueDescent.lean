import GLCCurveModuleGlue
import Mathlib.RingTheory.LocalProperties.Exactness

/-! Effective descent of isomorphisms. The overlap test clears a denominator
on the first open and compares the resulting numerators on the second. -/
namespace GLCJet.Glue
open GLCCurveModuleGlue
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

variable {J X Y : Type} [CommRing J] [AddCommGroup X] [Module J X]
  [AddCommGroup Y] [Module J Y]

theorem descend {R : Type} [CommRing R] {s : Set R} [Finite s]
    (hs : Ideal.span s = ⊤) (u : R →+* J) (hu : Function.Injective u)
    (N : s → Type) [∀ i, AddCommGroup (N i)] [∀ i, Module J (N i)]
    (r : ∀ i, X →ₗ[J] N i) (l : ∀ i, Y →ₗ[J] N i)
    [∀ i, IsLocalizedModule (.powers (u i.val)) (r i)]
    [∀ i, IsLocalizedModule (.powers (u i.val)) (l i)]
    (T : ∀ i, N i ≃ₗ[J] N i)
    (h : ∀ (x : X) (i j : s) (y : Y) (c : J), l i y = c • T i (r i x) →
      ∃ n : ℕ, (u i.val)^n • l j y = (u i.val)^n • (c • T j (r j x))) :
    ∃! E : X ≃ₗ[J] Y, ∀ i x, l i (E x) = T i (r i x) := by
  let t := u '' s
  let e : s ≃ t := Equiv.Set.imageOfInjOn u s hu.injOn
  letI : Finite t := Finite.of_surjective e e.surjective
  have ht : Ideal.span t = ⊤ := by unfold t; rw [← Ideal.map_span,hs,Ideal.map_top]
  have he (i : t) : u (e.symm i).val = i.val := congrArg Subtype.val (e.apply_symm_apply i)
  let L (i : t) := l (e.symm i)
  let D (i : t) := r (e.symm i)
  letI ll (i : t) : IsLocalizedModule (.powers i.val) (L i) := by
    unfold L
    rw [← he i]
    infer_instance
  letI dd (i : t) : IsLocalizedModule (.powers i.val) (D i) := by
    unfold D
    rw [← he i]
    infer_instance
  let A (i : t) := (T (e.symm i)).toLinearMap.comp (D i)
  have hm (x : X) : Matches L (fun i => A i x) := by
    intro i j
    obtain ⟨⟨y,c⟩,hy⟩ := IsLocalizedModule.surj (.powers i.val) (L i) (A i x)
    change (c : J) • A i x = L i y at hy
    obtain ⟨n,hn⟩ := h x (e.symm i) (e.symm j) y c hy.symm
    rw [he] at hn
    let g := LocalizedModule.mkLinearMap (.powers i.val) (N (e.symm j))
    apply IsLocalizedModule.smul_injective g c
    simp only [Submonoid.smul_def,← map_smul,hy,IsLocalizedModule.map_apply]
    rw [map_smul (A j)]
    exact (IsLocalizedModule.eq_iff_exists (.powers i.val) g).mpr ⟨⟨_,n,rfl⟩,hn⟩
  obtain ⟨v,hv,huniq⟩ := glue_hom L ht A hm
  have hb : Function.Bijective v := by
    apply bijective_of_isLocalized_span t ht _ D _ L
    intro i
    have a : IsLocalizedModule.map (.powers i.val) (D i) (L i) v =
        (T (e.symm i)).toLinearMap := by
      apply IsLocalizedModule.linearMap_ext (.powers i.val) (D i) (L i)
      rw [IsLocalizedModule.map_comp]
      exact hv i
    rw [a]
    exact (T _).bijective
  refine ⟨LinearEquiv.ofBijective v hb,?_,?_⟩
  · intro i x
    have a := hv (e i)
    unfold A L D at a
    rw [e.symm_apply_apply] at a
    exact LinearMap.congr_fun a x
  · intro w hw
    exact LinearEquiv.ext fun x => LinearMap.congr_fun (huniq w.toLinearMap
      (fun i => LinearMap.ext (hw (e.symm i)))) x

end
end GLCJet.Glue
