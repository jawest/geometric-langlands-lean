import GLCAffinePullbackNatural
import GLCSchemeModuleComposition

/-! Tensor cancellation and scheme-composition transport for affine towers. -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineTildeFunctor
open GLCAffineTildeBaseChangeMap GLCAffineTildeHomUnique GLCAffinePullbackHom
open GLCAffinePullbackNatural
namespace GLCAffinePullbackTower
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

section Transport
variable {X Y Z : Scheme.{u}} {g : X ⟶ Y} {f : Y ⟶ Z} {k : X ⟶ Z}

/-- The pullback comparison with an explicitly identified composite. -/
def pullAlong (e : g ≫ f = k) : pull f ⋙ pull g ≅ pull k :=
  pullCompIso g f ≪≫ eqToIso (congrArg (fun h : X ⟶ Z => pull h) e)

/-- The pushforward comparison with an explicitly identified composite. -/
def pushAlong (e : g ≫ f = k) : push k ≅ push g ⋙ push f :=
  eqToIso (congrArg (fun h : X ⟶ Z => push h) e.symm) ≪≫ pushCompIso g f

theorem pullAlong_transpose (e : g ≫ f = k) {N : Z.Modules} {M : X.Modules}
    (h : (pull k).obj N ⟶ M) :
    ((schemeAdj f).comp (schemeAdj g)).homEquiv N M ((pullAlong e).hom.app N ≫ h) =
      (schemeAdj k).homEquiv N M h ≫ (pushAlong e).hom.app M := by
  subst k
  simpa only [pullAlong, pushAlong, Iso.trans_hom, eqToIso.hom, eqToHom_refl,
    Category.comp_id, Category.id_comp] using pullCompIso_homEquiv g f h

/-- At the whole scheme the identification of pushforwards leaves each section unchanged. -/
theorem pushAlong_top (e : g ≫ f = k) (M : X.Modules)
    (x : ((push k).obj M).val.obj (op ⊤)) :
    ((pushAlong e).hom.app M).val.app (op ⊤) x = x := by
  subst k
  exact pushCompIso_app g f M ⊤ x

end Transport

section Tower
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
variable [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap S T))
local notation "k" => Spec.map (CommRingCat.ofHom (algebraMap R T))
local notation "AR" => Spec (CommRingCat.of R)
local notation "AS" => Spec (CommRingCat.of S)
local notation "AT" => Spec (CommRingCat.of T)
local notation "MS" => GLCAffineLocalizedBaseChange.Over (S := S)
local notation "MT" => GLCAffineLocalizedBaseChange.Over (S := T)

theorem specTower : g ≫ f = k := by
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R S T).symm

/-- The algebraic comparison is the pinned scalar-tower tensor equivalence. -/
def cancelTensor (M : ModuleCat.{u} R) : MT (MS M) ≃ₗ[T] MT M :=
  AlgebraTensorModule.cancelBaseChange R S T T M

theorem cancelTensor_tmul (M : ModuleCat.{u} R) (t : T) (s : S) (m : M) :
    cancelTensor (S := S) (T := T) M (t ⊗ₜ[S] (s ⊗ₜ[R] m)) = (s • t) ⊗ₜ[R] m := rfl

/-- Tensor cancellation is natural on the actual scalar-extension functors. -/
theorem cancelTensor_natural {M N : ModuleCat.{u} R} (b : M ⟶ N) :
    (tensorFunctor S T).map ((tensorFunctor R S).map b) ≫
        (cancelTensor (S := S) (T := T) N).toModuleIso.hom =
      (cancelTensor (S := S) (T := T) M).toModuleIso.hom ≫ (tensorFunctor R T).map b := by
  apply ModuleCat.hom_ext
  apply AlgebraTensorModule.ext
  intro t x
  induction x using TensorProduct.induction_on with
  | zero =>
      simp only [TensorProduct.tmul_zero, LinearMap.map_zero]
  | tmul s m =>
      rfl
  | add x y hx hy =>
      simp only [TensorProduct.tmul_add, LinearMap.map_add, hx, hy]

def cancelTensorNatIso : tensorFunctor R S ⋙ tensorFunctor S T ≅ tensorFunctor R T :=
  NatIso.ofComponents (fun M => (cancelTensor (S := S) (T := T) M).toModuleIso) (by
    intro M N b
    exact cancelTensor_natural (S := S) (T := T) b)

end Tower
end
end GLCAffinePullbackTower
