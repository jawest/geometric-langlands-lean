import GLCAffineCartierReadTransition
import GLCAffineCartierPatchIso
import GLCAffineCartierUniversalLine

/-!
# Reconstruct a sheaf from the two associated chart restrictions

The transposes of the chart frames give a cone over the two direct-image
maps. Its lift into the equalizer is an isomorphism on each chart subopen.
Both components of the recovered isomorphism are the supplied frames.
-/

open CategoryTheory AlgebraicGeometry Opposite
open GLCSchemeModulePullback GLCSchemeModuleComposition
open GLC1.ProjectiveLine.TwoChart (model chartMap Side)
open GLC1.ProjectiveLine.Charts (onOverlap onOverlap_adjoint)
namespace GLCAffineCartier.Recovery
open TwoChart Punctured Geometry Descent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

private theorem adj_bijective {X Z : Scheme.{u}} (j : X ⟶ Z) [IsOpenImmersion j]
    {M : Z.Modules} {N : X.Modules} (e : (pull j).obj M ≅ N) (U : Z.Opens)
    (hu : U ≤ j.opensRange) :
    Function.Bijective (((schemeAdj j).homEquiv M N e.hom).val.app (op U)) := by
  have hb := ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.evaluation.{u} X.ringCatSheaf (op (j ⁻¹ᵁ U))).mapIso e).hom
  exact hb.comp (unit_bijective j M U hu)

private theorem lift_frames {W X Y Z : Scheme.{u}}
    {p : W ⟶ X} {q : W ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
    {A : X.Modules} {B : Y.Modules} {D : W.Modules} {L : Z.Modules}
    (h : IsPullback p q i j) (u : (pull p).obj A ≅ D) (v : (pull q).obj B ≅ D)
    (a : (pull i).obj L ≅ A) (b : (pull j).obj L ≅ B)
    (he : (onOverlap i p (p ≫ i) rfl a).hom ≫ u.hom =
      (onOverlap j q (p ≫ i) h.w.symm b).hom ≫ v.hom) :
    ∃ f : L ⟶ glue h u v,
      f ≫ left h u v = (schemeAdj i).homEquiv L A a.hom ∧
      f ≫ right h u v = (schemeAdj j).homEquiv L B b.hom := by
  have e := congrArg ((schemeAdj (p ≫ i)).homEquiv L D) he
  rw [onOverlap_adjoint, onOverlap_adjoint] at e
  let r := square h u v
  exact ⟨r.lift _ _ e, r.lift_fst _ _ e, r.lift_snd _ _ e⟩

variable {k : Type u} [Field k] (P : Modules k)
local notation "j₀" => chartMap k Side.zero
local notation "j₁" => chartMap k Side.infinity
local notation "H" => intersection k

variable {M : (model k).Modules}
  (a : (pull (chartMap k Side.zero)).obj M ≅ chartSheaf P.zero)
  (b : (pull (chartMap k Side.infinity)).obj M ≅ chartSheaf P.infinity)
  (h : (onOverlap (chartMap k Side.zero) (zeroMap k) (zeroMap k ≫ chartMap k Side.zero)
          rfl a).hom ≫ (zeroFrame P).hom =
       (onOverlap (chartMap k Side.infinity) (infinityMap k) (zeroMap k ≫ chartMap k Side.zero)
          (intersection k).w.symm b).hom ≫ (infinityFrame P).hom)

include h in
theorem fromFrames :
    ∃ e : M ≅ sheaf P,
      (pull j₀).map e.hom ≫ (recoverZero P).hom = a.hom ∧
      (pull j₁).map e.hom ≫ (recoverInfinity P).hom = b.hom := by
  obtain ⟨f, h₀, h₁⟩ := lift_frames (L := M) H (zeroFrame P) (infinityFrame P) a b h
  haveI : IsIso f := by
    apply Signed.patch_iso (Forms.atlas k)
    rintro U ⟨s, hs⟩
    cases s
    · apply Signed.bijective_of_projection f _ U
        (left_bijective H (zeroFrame P) (infinityFrame P) U hs)
      rw [h₀]
      exact adj_bijective j₀ a U hs
    · apply Signed.bijective_of_projection f _ U
        (right_bijective H (zeroFrame P) (infinityFrame P) U hs)
      rw [h₁]
      exact adj_bijective j₁ b U hs
  refine ⟨asIso f, ?_, ?_⟩
  · apply ((schemeAdj j₀).homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left]
    exact (congrArg (f ≫ ·) (((schemeAdj j₀).homEquiv _ _).apply_symm_apply
      (left H (zeroFrame P) (infinityFrame P)))).trans h₀
  · apply ((schemeAdj j₁).homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left]
    exact (congrArg (f ≫ ·) (((schemeAdj j₁).homEquiv _ _).apply_symm_apply
      (right H (zeroFrame P) (infinityFrame P)))).trans h₁

theorem reconstruction (C D : Chart (baseOpen k))
    (f : (pull j₀).obj M ≅ chartSheaf C) (g : (pull j₁).obj M ≅ chartSheaf D) :
    ∃ P : Modules k, Nonempty (M ≅ sheaf P) := by
  obtain ⟨e, he⟩ := read_frames C D (N := (pull (zeroMap k ≫ chartMap k Side.zero)).obj M)
    (onOverlap j₀ (zeroMap k) (zeroMap k ≫ j₀) rfl f)
    (onOverlap j₁ (infinityMap k) (zeroMap k ≫ j₀) (H).w.symm g)
  obtain ⟨i, _⟩ := fromFrames (pair C D e) (M := M) f g he
  exact ⟨pair C D e, ⟨i⟩⟩

end
end GLCAffineCartier.Recovery
