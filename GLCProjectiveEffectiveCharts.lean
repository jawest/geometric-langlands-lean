import GLCProjectiveEffectiveGlue

/-! Pulling back the matching-pair sheaf recovers the two modules. The overlap square identifies the actual changes of frame. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Effective
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open Polynomial TwoChart InfLine Cartier.Direct
open LaurentPolynomial (T)

open GLCSchemeModuleComposition
variable {A W Z : Scheme.{u}} (i : Side.{u} → (A ⟶ Z)) (p : Side.{u} → (W ⟶ A))
  (l : W ⟶ Z) (w : ∀ a, p a ≫ i a = l)
  [∀ a, IsOpenImmersion (i a)] [∀ a, IsOpenImmersion (p a)]
  (c : IsPullback (p Side.zero) (p Side.infinity) (i Side.zero) (i Side.infinity))
  {M : A.Modules} {N : W.Modules} (t : ∀ a, (pull (p a)).obj M ≅ N)

def along (a : Side.{u}) : (push (i a)).obj M ⟶ (push l).obj N :=
  bring _ _ _ (w a) ((schemeAdj (p a)).homEquiv M N (t a).hom)

omit [∀ a, IsOpenImmersion (i a)] in
private theorem onto (a : Side.{u}) (U : Z.Opens) (h : i a ⁻¹ᵁ U ≤ (p a).opensRange) :
    Function.Bijective ((along i p l w t a).val.app (op U)) := by
  have eq := w a
  subst l
  have hb := ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.evaluation.{u} W.ringCatSheaf (op (p a ⁻¹ᵁ i a ⁻¹ᵁ U))).mapIso (t a)).hom
  exact hb.comp (GLCAffineCartier.Geometry.unit_bijective (p a) M _ h)

local notation "r" => along i p l w t
private theorem sameRange {f g : W ⟶ A} [IsOpenImmersion f] [IsOpenImmersion g]
    (eq : f = g) : f.opensRange = g.opensRange := by subst g; rfl

include c in
theorem bij (a : Side.{u}) (U : Z.Opens) (h : U ≤ (i a).opensRange) :
    Function.Bijective ((pr r a).val.app (op U)) := by
  cases a
  · have e : (p Side.infinity).opensRange = (i Side.infinity) ⁻¹ᵁ (i Side.zero).opensRange := by
      exact (sameRange c.isoPullback_hom_snd.symm).trans
        ((Scheme.Hom.opensRange_comp_of_isIso c.isoPullback.hom
          (pullback.snd (i Side.zero) (i Side.infinity))).trans
            (IsOpenImmersion.opensRange_pullback_snd_of_left _ _))
    exact Charts.first_bijective (Equalizer.lift_on_open _ _ (pb r) U)
      (matched r U) (onto i p l w t Side.infinity U
        (((i Side.infinity).preimage_le_preimage_of_le h).trans e.ge))
  · have e : (p Side.zero).opensRange = (i Side.zero) ⁻¹ᵁ (i Side.infinity).opensRange := by
      exact (sameRange c.isoPullback_hom_fst.symm).trans
        ((Scheme.Hom.opensRange_comp_of_isIso c.isoPullback.hom
          (pullback.fst (i Side.zero) (i Side.infinity))).trans
            (IsOpenImmersion.opensRange_pullback_fst_of_right _ _))
    exact Charts.first_bijective (Equalizer.lift_on_open _ _ (pb r).flip U)
      (fun x => (matched r U x).symm) (onto i p l w t Side.zero U
        (((i Side.zero).preimage_le_preimage_of_le h).trans e.ge))

include c
def recover (a : Side.{u}) : (pull (i a)).obj (pairs r) ≅ M :=
  haveI := GLCOpenModuleCriterion.isIso_adjoint (i a) (pr r a) (bij i p l w c t a)
  asIso (((schemeAdj (i a)).homEquiv _ _).symm (pr r a))

def onCommon (a : Side.{u}) :=
  Charts.onOverlap (i a) (p a) l (w a) (recover i p l w c t a)

omit c in
private theorem bring_eq {X Y S : Scheme.{u}} {F : Y.Modules} {G : X.Modules}
    (v : Y ⟶ S) (q : X ⟶ Y) (m : X ⟶ S) (h : q ≫ v = m)
    (a : (pull q).obj F ⟶ G) :
    Equalizer.boundary v q m h F G a = bring v q m h ((schemeAdj q).homEquiv F G a) := by
  subst m
  simp only [Equalizer.boundary, pushCompIso, Iso.refl_inv, NatTrans.id_app,
    eqToHom_refl, Category.comp_id]
  rfl

theorem comparison (a : Side.{u}) :
    (schemeAdj l).homEquiv _ _ ((onCommon i p l w c t a).hom ≫ (t a).hom) =
        pr r a ≫ (r) a := by
  have e : (schemeAdj (i a)).homEquiv _ _ (recover i p l w c t a).hom = pr r a :=
    ((schemeAdj (i a)).homEquiv _ _).apply_symm_apply _
  rw [onCommon, Charts.onOverlap_adjoint, e, bring_eq]
  rfl

theorem agrees :
    (onCommon i p l w c t Side.zero).hom ≫ (t Side.zero).hom =
    (onCommon i p l w c t Side.infinity).hom ≫ (t Side.infinity).hom := by
  apply ((schemeAdj l).homEquiv _ _).injective
  rw [comparison, comparison, (pb r).w]

end
end GLC1.ProjectiveLine.Effective
