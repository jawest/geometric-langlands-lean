import GLCOpenModuleCriterion
import GLCProjectiveLineEqualizer

/-!
# Chart trivializations of the equalizer sheaf

On opens contained in one chart, the other chart maps bijectively to
the overlap. The equalizer therefore projects bijectively to the chosen
chart. Transposing gives the chart isomorphisms of sheaves of modules.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open GLCSchemeModulePullback GLCSchemeModuleComposition
set_option warningAsError true
set_option maxHeartbeats 850000

namespace GLC1.ProjectiveLine.Charts
noncomputable section
universe u
open Equalizer

section
variable {Z X Y : Scheme.{u}}
local notation "𝒪₁" A => SheafOfModules.unit (Scheme.ringCatSheaf A)

private theorem iso_app {M N : Y.Modules} (e : M ≅ N) (U : Y.Opens) :
    Function.Bijective (e.hom.val.app (op U)) :=
  ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.evaluation.{u} Y.ringCatSheaf (op U)).mapIso e).hom

private theorem unit_bijective (p : X ⟶ Y) [IsOpenImmersion p]
    {M : Y.Modules} (e : M ≅ (𝒪₁ Y)) (U : Y.Opens) (hu : U ≤ p.opensRange) :
    Function.Bijective (((schemeAdj p).unit.app M).val.app (op U)) := by
  let d := (pull p).mapIso e ≪≫ pullUnitIso p
  have h : (schemeAdj p).unit.app M ≫ (push p).map d.hom = e.hom ≫ toPushUnit p := by
    refine ((schemeAdj p).homEquiv_unit _ _ d.hom).symm.trans ?_
    change (schemeAdj p).homEquiv _ _ ((pull p).map e.hom ≫ (pullUnitIso p).hom) = _
    rw [Adjunction.homEquiv_naturality_left, pullUnitIso_transpose]
  letI := p.isIso_app U hu
  have hb : Function.Bijective ((e.hom ≫ toPushUnit p).val.app (op U)) := by
    have ht : Function.Bijective ((toPushUnit p).val.app (op U)) := by
      change Function.Bijective (fun x : Γ(Y, U) =>
        ((toPushUnit p).val.app (op U) x : Γ(X, p ⁻¹ᵁ U)))
      simp only [toPushUnit_app]
      exact ConcreteCategory.bijective_of_isIso (p.app U)
    exact ht.comp (iso_app e U)
  rw [← h] at hb
  exact (Function.Bijective.of_comp_iff' (iso_app ((push p).mapIso d) U) _).mp hb

private theorem boundary_bijective (j : Y ⟶ Z) (p : X ⟶ Y) [IsOpenImmersion p]
    (i : X ⟶ Z) (h : p ≫ j = i) (M : Y.Modules) (N : X.Modules)
    (e : M ≅ (𝒪₁ Y)) (t : (pull p).obj M ≅ N) (U : Z.Opens)
    (hu : j ⁻¹ᵁ U ≤ p.opensRange) :
    Function.Bijective ((boundary j p i h M N t.hom).val.app (op U)) := by
  subst i
  exact (iso_app t (p ⁻¹ᵁ j ⁻¹ᵁ U)).comp (unit_bijective p e _ hu)

private theorem first_bijective {A B C D : Type u} {a : A → B} {b : A → C}
    {f : B → D} {g : C → D}
    (h : ∀ y z, (∃! x, a x = y ∧ b x = z) ↔ f y = g z)
    (hw : ∀ x, f (a x) = g (b x)) (hg : Function.Bijective g) :
    Function.Bijective a := by
  constructor
  · intro x y e
    have eb : b x = b y := hg.1 ((hw x).symm.trans ((congrArg f e).trans (hw y)))
    exact ((h _ _).mpr (hw y)).unique ⟨e, eb⟩ ⟨rfl, rfl⟩
  · intro y
    obtain ⟨z, hz⟩ := hg.2 (f y)
    obtain ⟨x, hx, _⟩ := (h _ _).mpr hz.symm
    exact ⟨x, hx.1⟩

end

open TwoChart Twist
variable (k : Type u) [Field k] (z : ℤ)
local notation "Y₀" => model k
local notation "j₀" => chartMap k Side.zero
local notation "j₁" => chartMap k Side.infinity
local notation "p₀" => projection k Side.zero
local notation "p₁" => projection k Side.infinity

instance projection_open (i : Side.{u}) : IsOpenImmersion (projection k i) := by
  cases i <;> unfold projection <;> dsimp only <;> infer_instance

theorem fromInfinity_bijective_on_zero (U : (Y₀).Opens) (hu : U ≤ (j₀).opensRange) :
    Function.Bijective ((fromInfinity k z).val.app (op U)) := by
  have hr : (p₁).opensRange = j₁ ⁻¹ᵁ (j₀).opensRange :=
    (Scheme.Hom.opensRange_comp_of_isIso (overlapIso k).hom (pullback.snd j₀ j₁)).trans
      (IsOpenImmersion.opensRange_pullback_snd_of_left j₀ j₁)
  exact boundary_bijective j₁ p₁ (inclusion k) (intersection k).w.symm (chartLine k)
      (restricted k Side.zero) GLCAffineTildeUnit.sheafIso
      ((twist k z).change Side.infinity Side.zero) U
      (((j₁).preimage_le_preimage_of_le hu).trans hr.ge)

theorem left_bijective (U : (Y₀).Opens) (hu : U ≤ (j₀).opensRange) :
    Function.Bijective ((left k z).val.app (op U)) := by
  have hb := fromInfinity_bijective_on_zero k z U hu
  exact first_bijective (sections_iff k z U) (compatible k z U) hb

theorem fromZero_bijective_on_infinity (U : (Y₀).Opens) (hu : U ≤ (j₁).opensRange) :
    Function.Bijective ((fromZero k).val.app (op U)) := by
  have hr : (p₀).opensRange = j₀ ⁻¹ᵁ (j₁).opensRange :=
    (Scheme.Hom.opensRange_comp_of_isIso (overlapIso k).hom (pullback.fst j₀ j₁)).trans
      (IsOpenImmersion.opensRange_pullback_fst_of_right j₁ j₀)
  exact boundary_bijective j₀ p₀ (inclusion k) rfl (chartLine k) (restricted k Side.zero)
      GLCAffineTildeUnit.sheafIso (Iso.refl _) U
      (((j₀).preimage_le_preimage_of_le hu).trans hr.ge)

theorem right_bijective (U : (Y₀).Opens) (hu : U ≤ (j₁).opensRange) :
    Function.Bijective ((right k z).val.app (op U)) := by
  have hb := fromZero_bijective_on_infinity k U hu
  refine first_bijective (b := (left k z).val.app (op U))
    (f := (fromInfinity k z).val.app (op U)) ?_ (fun x => (compatible k z U x).symm) hb
  intro s t
  exact (existsUnique_congr (fun _ => and_comm)).trans ((sections_iff k z U t s).trans eq_comm)

/-- The adjoints of the equalizer projections give the actual chart isomorphisms. -/
def zeroIso : (pull j₀).obj (sheaf k z) ≅ chartLine k :=
  haveI := GLCOpenModuleCriterion.isIso_adjoint j₀ (left k z) (left_bijective k z)
  asIso (((schemeAdj j₀).homEquiv _ _).symm (left k z))

def infinityIso : (pull j₁).obj (sheaf k z) ≅ chartLine k :=
  haveI := GLCOpenModuleCriterion.isIso_adjoint j₁ (right k z) (right_bijective k z)
  asIso (((schemeAdj j₁).homEquiv _ _).symm (right k z))

/-- Pull the chart isomorphism to the intersection, using the specified
equality of the composite with the inclusion of the common open. -/
def onOverlap {X Y Z : Scheme.{u}} (j : Y ⟶ Z) (p : X ⟶ Y) (i : X ⟶ Z)
    (h : p ≫ j = i) {M : Z.Modules} {N : Y.Modules} (e : (pull j).obj M ≅ N) :
    (pull i).obj M ≅ (pull p).obj N :=
  eqToIso (congrArg (fun r => (pull r).obj M) h.symm) ≪≫
    ((pullCompIso p j).app M).symm ≪≫ (pull p).mapIso e

private theorem onOverlap_adjoint {X Y Z : Scheme.{u}} (j : Y ⟶ Z) (p : X ⟶ Y)
    (i : X ⟶ Z) (h : p ≫ j = i) {M : Z.Modules} {N : Y.Modules}
    (e : (pull j).obj M ≅ N) {B : X.Modules} (t : (pull p).obj N ⟶ B) :
    (schemeAdj i).homEquiv _ _ ((onOverlap j p i h e).hom ≫ t) =
      (schemeAdj j).homEquiv _ _ e.hom ≫ boundary j p i h N B t := by
  subst i
  have hh := pullCompIso_homEquiv p j ((onOverlap j p (p ≫ j) rfl e).hom ≫ t)
  have hc : (pullCompIso p j).hom.app M ≫ (onOverlap j p (p ≫ j) rfl e).hom ≫ t =
      (pull p).map e.hom ≫ t := by
    simp [onOverlap]
  rw [hc] at hh
  change (schemeAdj j).homEquiv M ((push p).obj B)
      ((schemeAdj p).homEquiv ((pull j).obj M) B ((pull p).map e.hom ≫ t)) =
    (schemeAdj (p ≫ j)).homEquiv M B ((onOverlap j p (p ≫ j) rfl e).hom ≫ t) ≫
      (pushCompIso p j).hom.app B at hh
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right] at hh
  simpa only [boundary, pushCompIso, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    eqToHom_refl, Category.comp_id] using hh.symm

theorem zero_adjoint :
    (schemeAdj j₀).homEquiv _ _ (zeroIso k z).hom = left k z :=
  ((schemeAdj j₀).homEquiv _ _).apply_symm_apply _

theorem infinity_adjoint :
    (schemeAdj j₁).homEquiv _ _ (infinityIso k z).hom = right k z :=
  ((schemeAdj j₁).homEquiv _ _).apply_symm_apply _

def zeroOverlap := onOverlap j₀ p₀ (inclusion k) rfl (zeroIso k z)

def infinityOverlap :=
  onOverlap j₁ p₁ (inclusion k) (intersection k).w.symm (infinityIso k z)

/-- In the two chart trivializations the actual transition on D(X)
is the specified multiplication by X^z in the zero-chart coordinates. -/
theorem transition :
    (infinityOverlap k z).inv ≫ (zeroOverlap k z).hom =
      ((twist k z).change Side.infinity Side.zero).hom := by
  rw [Iso.inv_comp_eq]
  apply ((schemeAdj (inclusion k)).homEquiv _ _).injective
  unfold zeroOverlap infinityOverlap
  have h := onOverlap_adjoint j₀ p₀ (inclusion k) rfl (zeroIso k z)
    (𝟙 (restricted k Side.zero))
  rw [Category.comp_id, zero_adjoint] at h
  rw [h, onOverlap_adjoint, infinity_adjoint]
  exact (square k z).w

end
end GLC1.ProjectiveLine.Charts
