import GLCAffinePushGlobal
import GLCAffineTildeBaseChangeMap

/-! The Hom comparison for the canonical affine pullback morphism. -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCAffineTildeLocalQuotient GLCAffineTildeHomEquiv
open GLCAffinePushGlobal GLCAffineTildeBaseChangeMap GLCAffineTildeHomUnique
namespace GLCAffinePullbackHom
noncomputable section
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable (M : ModuleCat.{u} R)
local notation "F" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "AR" => Spec (CommRingCat.of R)
local notation "AS" => Spec (CommRingCat.of S)
local notation "T" => GLCAffineLocalizedBaseChange.Over (S := S) M
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

/-- Postcomposition by the inverse global-section isomorphism. -/
def pushGlobalHom (G : (AS).Modules) :
    (M ⟶ (ModuleCat.restrictScalars (algebraMap R S)).obj (Global G)) ≃
      (M ⟶ Global ((push F).obj G)) :=
  Iso.homCongr (Iso.refl M) (LinearEquiv.toModuleIso (pushGlobal G)).symm

theorem pushGlobalHom_apply (G : (AS).Modules)
    (a : M ⟶ (ModuleCat.restrictScalars (algebraMap R S)).obj (Global G)) (m : M) :
    pushGlobalHom M G a m = (pushGlobal G).symm (a m) := rfl

local notation "res" => ModuleCat.restrictScalars (algebraMap R S)

local instance restrictedTower (N : ModuleCat.{u} S) :
    IsScalarTower R S ↑((res).obj N) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- The tensor mapping property for the tensor product with the given algebra instance. -/
def tensorHom (N : ModuleCat.{u} S) : (T ⟶ N) ≃ (M ⟶ (res).obj N) where
  toFun a := ModuleCat.ofHom (X := M) (Y := (res).obj N)
    (TensorProduct.AlgebraTensorModule.curry (P := ↑((res).obj N)) a.hom 1)
  invFun b := ModuleCat.ofHom (X := T) (Y := N)
    (TensorProduct.AlgebraTensorModule.lift (P := ↑((res).obj N)) (LinearMap.toSpanSingleton S _ b.hom))
  left_inv a := by
    apply ModuleCat.hom_ext
    apply TensorProduct.AlgebraTensorModule.ext (P := ↑((res).obj N))
    intro s m
    change TensorProduct.AlgebraTensorModule.lift (P := ↑((res).obj N))
      (LinearMap.toSpanSingleton S _ (TensorProduct.AlgebraTensorModule.curry
        (P := ↑((res).obj N)) a.hom 1)) (s ⊗ₜ[R] m) = a.hom (s ⊗ₜ[R] m)
    rw [TensorProduct.AlgebraTensorModule.lift_tmul]
    change s • a.hom ((1 : S) ⊗ₜ[R] m) = a.hom (s ⊗ₜ[R] m)
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  right_inv b := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    change TensorProduct.AlgebraTensorModule.lift (P := ↑((res).obj N))
      (LinearMap.toSpanSingleton S _ b.hom) ((1 : S) ⊗ₜ[R] m) = b.hom m
    rw [TensorProduct.AlgebraTensorModule.lift_tmul]
    exact one_smul S (b.hom m)

theorem tensorHom_apply {N : ModuleCat.{u} S} (a : T ⟶ N) (m : M) :
    tensorHom M N a m = a ((1 : S) ⊗ₜ[R] m) := rfl

/-- Compose the two affine mapping properties with the sheaf and scalar adjunctions. -/
def compareHom (G : (AS).Modules) : (tilde T ⟶ G) ≃ ((pull F).obj (tilde M) ⟶ G) :=
  (homEquiv T G).trans
    ((tensorHom M (Global G)).trans
      ((pushGlobalHom M G).trans
        ((homEquiv M ((push F).obj G)).symm.trans
          ((SheafOfModules.pullbackPushforwardAdjunction (ringMap F)).homEquiv _ _).symm)))

/-- The actual transpose carries a global numerator to the tensor-extension numerator. -/
theorem toPush_numerator (m : M) :
    (toPush (S := S) M).val.app (op (⊤ : (AR).Opens)) (numerator M ⊤ m) =
      numerator T ⊤ ((1 : S) ⊗ₜ[R] m) := by
  have h := toPush_fraction (S := S) M (⊤ : (AR).Opens) m 1
    (fun _ _ => Submonoid.one_mem _)
  simpa only [map_one] using h

/-- The Hom comparison is precomposition by the already constructed fraction map,
not merely a bijection between Hom types. -/
theorem compareHom_apply {G : (AS).Modules} (g : tilde T ⟶ G) :
    compareHom M G g = pullToTensor (S := S) M ≫ g := by
  let e := (SheafOfModules.pullbackPushforwardAdjunction (ringMap F)).homEquiv
    (tilde M) G
  apply e.injective
  simp only [e, compareHom, Equiv.trans_apply, Equiv.apply_symm_apply,
    Adjunction.homEquiv_naturality_right, pullToTensor_transpose]
  apply (homEquiv M ((push F).obj G)).injective
  rw [Equiv.apply_symm_apply]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  rw [pushGlobalHom_apply, tensorHom_apply, homEquiv_apply,
    homEquiv_apply]
  change g.val.app (op (⊤ : (AS).Opens)) (numerator T ⊤ ((1 : S) ⊗ₜ[R] m)) =
    g.val.app (op (⊤ : (AS).Opens))
      ((toPush (S := S) M).val.app (op (⊤ : (AR).Opens)) (numerator M ⊤ m))
  rw [toPush_numerator]

/-- The canonical affine pullback comparison is invertible for every module. -/
theorem pullToTensor_isIso : IsIso (pullToTensor (S := S) M) := by
  let A := (pull F).obj (tilde M)
  let c := pullToTensor (S := S) M
  let i : tilde T ⟶ A := (compareHom M A).symm (𝟙 A)
  have hi : c ≫ i = 𝟙 A := by
    rw [← compareHom_apply M i]
    exact Equiv.apply_symm_apply _ _
  refine ⟨⟨i, hi, ?_⟩⟩
  apply (compareHom M (tilde T)).injective
  rw [compareHom_apply, compareHom_apply, ← Category.assoc, hi,
    Category.id_comp, Category.comp_id]

end
end GLCAffinePullbackHom
