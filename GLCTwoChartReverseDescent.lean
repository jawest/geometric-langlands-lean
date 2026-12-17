import GLCProjectiveEffectiveCharts
import GLCAffineCartierPatchIso

/-! Reverse two-chart descent for independently supplied module sheaves.
No quasi-coherence or rank assertion is needed for the descent argument. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open GLCSchemeModulePullback GLCSchemeModuleComposition
namespace GLC1.ProjectiveLine.Effective.ReverseDescent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open TwoChart Cartier.Direct

variable {A W Z : Scheme.{u}} (i : Side.{u} → (A ⟶ Z)) (p : Side.{u} → (W ⟶ A))
  (l : W ⟶ Z) (w : ∀ a, p a ≫ i a = l)
  [∀ a, IsOpenImmersion (i a)] [∀ a, IsOpenImmersion (p a)]
  (c : IsPullback (p Side.zero) (p Side.infinity) (i Side.zero) (i Side.infinity))
  (covers : ∀ z : Z, ∃ a y, (i a).base y = z)
  {S : Z.Modules} {M : A.Modules} {N : W.Modules}
  (t : ∀ a, (pull (p a)).obj M ≅ N) (e : ∀ a, (pull (i a)).obj S ≅ M)

def patches : GLCAffineCartier.Forms.Patches Z where
  small U := ∃ a : Side.{u}, U ≤ (i a).opensRange
  down h hu := hu.imp fun _ g => h.trans g
  cover z := by
    obtain ⟨a,y,hy⟩ := covers z
    exact ⟨(i a).opensRange, ⟨y,hy⟩, a, le_rfl⟩

def leg (a : Side.{u}) : S ⟶ (push (i a)).obj M :=
  (schemeAdj (i a)).homEquiv S M (e a).hom

theorem leg_bij (a : Side.{u}) (U : Z.Opens) (hU : U ≤ (i a).opensRange) :
    Function.Bijective ((leg i e a).val.app (op U)) := by
  have hb := ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.evaluation.{u} A.ringCatSheaf (op (i a ⁻¹ᵁ U))).mapIso (e a)).hom
  exact hb.comp (GLCAffineCartier.Geometry.unit_bijective (i a) S U hU)

def commonFrame (a : Side.{u}) : (pull l).obj S ≅ N :=
  Charts.onOverlap (i a) (p a) l (w a) (e a) ≪≫ t a

private theorem boundary_bring {X Y V : Scheme.{u}} {F : Y.Modules} {G : X.Modules}
    (v : Y ⟶ V) (q : X ⟶ Y) (m : X ⟶ V) (h : q ≫ v = m)
    (a : (pull q).obj F ⟶ G) :
    Equalizer.boundary v q m h F G a = bring v q m h ((schemeAdj q).homEquiv F G a) := by
  subst m
  simp only [Equalizer.boundary, pushCompIso, Iso.refl_inv, NatTrans.id_app,
    eqToHom_refl, Category.comp_id]
  rfl

omit [∀ a, IsOpenImmersion (i a)] [∀ a, IsOpenImmersion (p a)] in
theorem common_transpose (a : Side.{u}) :
    (schemeAdj l).homEquiv S N (commonFrame i p l w t e a).hom =
      leg i e a ≫ along i p l w t a := by
  rw [commonFrame, Iso.trans_hom, Charts.onOverlap_adjoint, boundary_bring]
  rfl

local notation "r" => along i p l w t
variable (h : commonFrame i p l w t e Side.zero = commonFrame i p l w t e Side.infinity)

include h in
omit [∀ a, IsOpenImmersion (i a)] [∀ a, IsOpenImmersion (p a)] in
private theorem leg_agrees :
    leg i e Side.zero ≫ r Side.zero = leg i e Side.infinity ≫ r Side.infinity := by
  rw [← common_transpose, ← common_transpose, h]

def comparison : S ⟶ pairs r :=
  pullback.lift (leg i e Side.zero) (leg i e Side.infinity) (leg_agrees i p l w t e h)

omit [∀ a, IsOpenImmersion (i a)] [∀ a, IsOpenImmersion (p a)] in
theorem comparison_proj (a : Side.{u}) :
    comparison i p l w t e h ≫ pr r a = leg i e a := by
  cases a
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _

def comparisonIso : S ≅ pairs r :=
  haveI : IsIso (comparison i p l w t e h) := by
    apply GLCAffineCartier.Signed.patch_iso (patches i covers)
    rintro U ⟨a,ha⟩
    apply GLCAffineCartier.Signed.bijective_of_projection _ (pr r a) U
      (bij i p l w c t a U ha)
    rw [comparison_proj]
    exact leg_bij i e a U ha
  asIso (comparison i p l w t e h)

theorem comparison_restrict (a : Side.{u}) :
    (pull (i a)).map (comparisonIso i p l w c covers t e h).hom ≫
      (recover i p l w c t a).hom = (e a).hom := by
  apply ((schemeAdj (i a)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left]
  have eq : (schemeAdj (i a)).homEquiv _ _ (recover i p l w c t a).hom = pr r a :=
    ((schemeAdj (i a)).homEquiv _ _).apply_symm_apply _
  rw [eq]
  exact comparison_proj i p l w t e h a

end
end GLC1.ProjectiveLine.Effective.ReverseDescent
