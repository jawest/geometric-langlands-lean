import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! Testing the universal property of a pullback by an open cover of the first factor. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Relative
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open AlgebraicGeometry
variable {P X Y Z : Scheme.{u}} (a : P ⟶ X) (b : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    (w : a ≫ f = b ≫ g)
local notation "π" => pullback.fst f g
local notation "ρ" => pullback.snd f g
local notation "q" => pullback.lift a b w

theorem local_iso {U V : Scheme.{u}} (i : U ⟶ X) (j : V ⟶ P) (s : V ⟶ U)
    (h : IsPullback j s a i) (e : IsPullback s (j ≫ b) (i ≫ f) g) :
    IsIso (pullback.snd q (pullback.fst π i)) := by
  let v := pullback.fst π i
  let t := pullback.snd π i
  have d : IsPullback t (v ≫ ρ) (i ≫ f) g :=
    (IsPullback.of_hasPullback π i).flip.paste_vert (IsPullback.of_hasPullback f g)
  let u := e.isoPullback ≪≫ d.isoPullback.symm
  have ht : u.hom ≫ t = s := by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, IsPullback.isoPullback_inv_fst,
      IsPullback.isoPullback_hom_fst]
  have hv : u.hom ≫ v ≫ ρ = j ≫ b := by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, IsPullback.isoPullback_inv_snd,
      IsPullback.isoPullback_hom_snd]
  have square : j ≫ q = u.hom ≫ v := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc]
      change j ≫ a = u.hom ≫ pullback.fst π i ≫ π
      rw [pullback.condition, ← Category.assoc, ht, h.w]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, hv]
  have outer : IsPullback j (u.hom ≫ t) (q ≫ π) i := by
    rw [ht, pullback.lift_fst]
    exact h
  have top := outer.of_bot square (IsPullback.of_hasPullback π i)
  change IsIso (pullback.snd q v)
  rw [← top.isoPullback_inv_snd]
  infer_instance

include w in
theorem cover_pullback (𝒰 : X.OpenCover)
    (h : ∀ i, ∃ (V : Scheme.{u}) (j : V ⟶ P) (s : V ⟶ 𝒰.obj i),
      IsPullback j s a (𝒰.map i) ∧ IsPullback s (j ≫ b) (𝒰.map i ≫ f) g) :
    IsPullback a b f g := by
  haveI : IsIso q := by
    apply IsLocalAtTarget.of_openCover (P := .isomorphisms Scheme) (𝒰.pullbackCover π)
    intro i
    obtain ⟨V,j,s,hj,hs⟩ := h i
    exact local_iso a b f g w (𝒰.map i) j s hj hs
  exact (IsPullback.of_hasPullback f g).of_iso (asIso q).symm (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (by simp [← Iso.eq_inv_comp]) (by simp [← Iso.eq_inv_comp])
    (by simp) (by simp)

end
end GLC1.ProjectiveLine.Cartier.Relative
