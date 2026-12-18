import GLCProjectiveEffectiveLiftedFrame

/-! Local rank one is stated using pullbacks to open subschemes. A basis on the reduction gives a local lift of 1, by comparing the two composite adjunctions. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.AFrame
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open Polynomial TwoChart InfLine
variable {k : Type u} [Field k]
local notation "𝒪" X => SheafOfModules.unit (Scheme.ringCatSheaf X)

variable {X Y V W : Scheme.{u}} {M : X.Modules}

def LocallyLine (M : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty ((pull U.ι).obj M ≅ 𝒪 U.toScheme)

def leg (f : Y ⟶ X) (e : (pull f).obj M ≅ 𝒪 Y) :=
  (schemeAdj f).homEquiv M _ e.hom

theorem leg_bijective (f : Y ⟶ X) [IsOpenImmersion f] (e : (pull f).obj M ≅ 𝒪 Y)
    (U : X.Opens) (h : U ≤ f.opensRange) :
    Function.Bijective ((leg f e).val.app (op U)) := by
  have hb := ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.evaluation.{u} Y.ringCatSheaf (op (f ⁻¹ᵁ U))).mapIso e).hom
  exact hb.comp (GLCAffineCartier.Geometry.unit_bijective f M U h)

theorem composite_onto (j : V ⟶ X) [IsOpenImmersion j] (p : W ⟶ V)
    (e : (pull j).obj M ≅ 𝒪 V) (U : X.Opens) (hu : U ≤ j.opensRange)
    (g : W ⟶ X) (h : p ≫ j = g) (hg : Function.Surjective (g.app U))
    (t : (pull g).obj M ≅ 𝒪 W) :
    Function.Surjective ((leg g t).val.app (op U)) := by
  subst g
  let b := Charts.onOverlap j p (p ≫ j) rfl e ≪≫ pullUnitIso p
  have hb : Function.Surjective ((leg (p ≫ j) b).val.app (op U)) := by
    unfold leg b
    rw [Iso.trans_hom, Charts.onOverlap_adjoint]
    have hb : Equalizer.boundary j p (p ≫ j) rfl (𝒪 V) (𝒪 W) (pullUnitIso p).hom =
        (push j).map (toPushUnit p) := by
      simp only [Equalizer.boundary, pushCompIso, Iso.refl_inv, NatTrans.id_app, eqToHom_refl,
        Category.comp_id]
      exact congrArg (push j).map (pullUnitIso_transpose p)
    rw [hb]
    intro a
    obtain ⟨x,hx⟩ := hg a
    obtain ⟨m,hm⟩ := (leg_bijective j e U hu).2 (j.app U x)
    refine ⟨m,?_⟩
    change (toPushUnit p).val.app (op (j ⁻¹ᵁ U)) ((leg j e).val.app (op U) m) = a
    rw [hm, toPushUnit_app]
    exact hx
  let u := b.symm ≪≫ t
  have he : leg (p ≫ j) t = leg (p ≫ j) b ≫ (push (p ≫ j)).map u.hom := by
    unfold leg
    rw [← Adjunction.homEquiv_naturality_right]
    simp [u]
  rw [he]
  have ht := ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.evaluation.{u} W.ringCatSheaf (op ((p ≫ j) ⁻¹ᵁ U))).mapIso u).hom
  exact ht.2.comp hb

theorem leg_onto (i : Y ⟶ X) (r : (pull i).obj M ≅ 𝒪 Y)
    (U : X.Opens) (e : (pull U.ι).obj M ≅ 𝒪 U.toScheme)
    (hi : Function.Surjective (i.app U)) : Function.Surjective ((leg i r).val.app (op U)) := by
  let V := i ⁻¹ᵁ U
  let p := i.resLE U V le_rfl
  let t := Charts.onOverlap i V.ι (V.ι ≫ i) rfl r ≪≫ pullUnitIso V.ι
  letI := V.ι.isIso_app V (by rw [Scheme.Opens.opensRange_ι])
  have h := ConcreteCategory.bijective_of_isIso (V.ι.app V)
  have ht := composite_onto U.ι p e U (by rw [Scheme.Opens.opensRange_ι])
    (V.ι ≫ i) (by unfold p; rw [Scheme.Hom.resLE_comp_ι]) (h.2.comp hi) t
  unfold leg t at ht
  rw [Iso.trans_hom, Charts.onOverlap_adjoint] at ht
  intro a
  obtain ⟨m,hm⟩ := ht (V.ι.app V a)
  refine ⟨m,h.1 ?_⟩
  have hb : Equalizer.boundary i V.ι (V.ι ≫ i) rfl (𝒪 Y) (𝒪 V.toScheme) (pullUnitIso V.ι).hom =
      (push i).map (toPushUnit V.ι) := by
    simp only [Equalizer.boundary, pushCompIso, Iso.refl_inv, NatTrans.id_app, eqToHom_refl,
      Category.comp_id]
    exact congrArg (push i).map (pullUnitIso_transpose V.ι)
  rw [hb] at hm
  exact (toPushUnit_app V.ι V _).symm.trans hm

end
end GLC1.ProjectiveLine.AFrame
