import Mathlib.Algebra.Category.Grp.FilteredColimits
import GLCAffineTildeUnit
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! Pullback of the free rank-one module along an actual scheme morphism. -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
namespace GLCSchemeModulePullback
noncomputable section
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
set_option warningAsError true
set_option maxHeartbeats 1000000

/-- The structure-sheaf map of the given scheme morphism, viewed as a map of ring sheaves. -/
def ringMap : Y.ringCatSheaf ⟶
    ((Opens.map f.base).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj X.ringCatSheaf :=
  ⟨whiskerRight f.c (forget₂ CommRingCat RingCat)⟩

abbrev push : X.Modules ⥤ Y.Modules := SheafOfModules.pushforward (ringMap f)
/-- The map of structure sheaves as a morphism of modules into the actual pushforward. -/
def toPushUnit : SheafOfModules.unit Y.ringCatSheaf ⟶
    (push f).obj (SheafOfModules.unit X.ringCatSheaf) :=
  ((push f).obj (SheafOfModules.unit X.ringCatSheaf)).unitHomEquiv.symm
    (PresheafOfModules.sectionsMk (fun U => (1 : Γ(X, f ⁻¹ᵁ U.unop))) (by
      intro U V i
      exact map_one (X.presheaf.map ((Opens.map f.base).map i.unop).op).hom))

theorem toPushUnit_app (U : Y.Opens) (s : Γ(Y, U)) :
    (toPushUnit f).val.app (op U) s = f.app U s := by
  change f.app U s * 1 = f.app U s
  exact mul_one _

theorem toPushUnit_specFraction {R S : CommRingCat.{u}} (g : R ⟶ S)
    (U : (Spec R).Opens) (a b : R)
    (h : ∀ p ∈ U, b ∈ (p : PrimeSpectrum.Top R).asIdeal.primeCompl) :
    (toPushUnit (Spec.map g)).val.app (op U) (StructureSheaf.const R a b U h) =
      StructureSheaf.const S (g a) (g b) (Spec.map g ⁻¹ᵁ U)
        (fun p hp => h (PrimeSpectrum.comap g.hom p) hp) := by
  rw [toPushUnit_app, Spec.map_app]
  exact StructureSheaf.comap_const _ _ _ le_rfl _ _ h

attribute [local instance] Types.instFunLike Types.instConcreteCategory in
instance push_isRightAdjoint : (push f).IsRightAdjoint := by
  infer_instance
abbrev pull : Y.Modules ⥤ X.Modules := SheafOfModules.pullback (ringMap f)

/-- Evaluation at the whole space determines a compatible family of sections. -/
def sectionsTop {Z : Scheme.{u}} (M : Z.Modules) : M.sections ≃ M.val.obj (op ⊤) where
  toFun s := s.val (op ⊤)
  invFun s := PresheafOfModules.sectionsMk
    (fun U => M.val.map (homOfLE (le_top : U.unop ≤ ⊤)).op s)
    (by
      intro U V i
      have h := CategoryTheory.congr_fun (M.val.map_comp
        (homOfLE (le_top : U.unop ≤ ⊤)).op i) s
      simpa only using h.symm)
  left_inv s := PresheafOfModules.sections_ext _ _ (fun U => s.property _)
  right_inv s := CategoryTheory.congr_fun (M.val.map_id (op ⊤)) s

/-- Restriction of scalars and preimage of the whole space do not change the
underlying type of the global sections on the source. -/
def pushTop (M : X.Modules) : ((push f).obj M).val.obj (op ⊤) ≃ M.val.obj (op ⊤) :=
  Equiv.refl _

def unitAdjointEquiv (M : X.Modules) :
    ((pull f).obj (SheafOfModules.unit Y.ringCatSheaf) ⟶ M) ≃
      (SheafOfModules.unit X.ringCatSheaf ⟶ M) :=
  ((SheafOfModules.pullbackPushforwardAdjunction (ringMap f)).homEquiv _ _).trans
    (((push f).obj M).unitHomEquiv.trans ((sectionsTop ((push f).obj M)).trans
      ((pushTop f M).trans ((sectionsTop M).symm.trans M.unitHomEquiv.symm))))

theorem unitAdjointEquiv_comp {M N : X.Modules}
    (g : (pull f).obj (SheafOfModules.unit Y.ringCatSheaf) ⟶ M) (h : M ⟶ N) :
    unitAdjointEquiv f N (g ≫ h) = unitAdjointEquiv f M g ≫ h := by
  apply (N.unitHomEquiv.trans (sectionsTop N)).injective
  simp only [Equiv.trans_apply, unitAdjointEquiv, Equiv.apply_symm_apply,
    Adjunction.homEquiv_naturality_right, SheafOfModules.unitHomEquiv_comp_apply]
  have top_comp (t : M.sections) :
      sectionsTop N (SheafOfModules.sectionsMap h t) = h.val.app (op ⊤) (sectionsTop M t) := rfl
  rw [top_comp, Equiv.apply_symm_apply]
  rfl

/-- The actual ringed pullback sends the free rank-one sheaf to the free rank-one sheaf. -/
def pullUnitIso :
    (pull f).obj (SheafOfModules.unit Y.ringCatSheaf) ≅ SheafOfModules.unit X.ringCatSheaf :=
  (show (coyoneda.obj (op (SheafOfModules.unit X.ringCatSheaf))).CorepresentableBy
      ((pull f).obj (SheafOfModules.unit Y.ringCatSheaf)) from
    ⟨unitAdjointEquiv f _, fun h g => unitAdjointEquiv_comp f g h⟩).uniqueUpToIso
      (show (coyoneda.obj (op (SheafOfModules.unit X.ringCatSheaf))).CorepresentableBy
          (SheafOfModules.unit X.ringCatSheaf) from ⟨Equiv.refl _, fun _ _ => rfl⟩)

theorem pullUnitIso_transpose :
    (SheafOfModules.pullbackPushforwardAdjunction (ringMap f)).homEquiv _ _
      (pullUnitIso f).hom = toPushUnit f := by
  apply (((push f).obj (SheafOfModules.unit X.ringCatSheaf)).unitHomEquiv.trans
    (sectionsTop _)).injective
  have h : (pullUnitIso f).hom =
      (unitAdjointEquiv f (SheafOfModules.unit X.ringCatSheaf)).symm (𝟙 _) := rfl
  have hh := (unitAdjointEquiv f (SheafOfModules.unit X.ringCatSheaf)).apply_symm_apply (𝟙 _)
  rw [← h] at hh
  have hh' := congrArg ((SheafOfModules.unit X.ringCatSheaf).unitHomEquiv.trans
    (sectionsTop _)) hh
  simp only [Equiv.trans_apply, unitAdjointEquiv, Equiv.apply_symm_apply] at hh'
  simpa only [Equiv.trans_apply, toPushUnit, Equiv.apply_symm_apply] using hh'

/-- A frame trivializes after applying the actual pullback functor. -/
def pullFrame {R : Type u} [CommRing R] {M : ModuleCat.{u} R}
    (e : M ≃ₗ[R] ModuleCat.of R R) (g : X ⟶ Spec (CommRingCat.of R)) :
    (pull g).obj (ModuleCat.tilde M) ≅ SheafOfModules.unit X.ringCatSheaf :=
  (pull g).mapIso (GLCAffineTildeUnit.frameIso e) ≪≫ pullUnitIso g

end
end GLCSchemeModulePullback
