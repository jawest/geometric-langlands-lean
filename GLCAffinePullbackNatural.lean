import GLCAffinePullbackHom

/-! Functoriality of the canonical affine pullback comparison in the module. -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCAffineTildeFunctor GLCAffineTildeBaseChangeMap
open GLCAffineTildeHomUnique GLCAffinePullbackHom
namespace GLCAffinePullbackNatural
noncomputable section
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
local notation "F" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "AR" => Spec (CommRingCat.of R)
local notation "AS" => Spec (CommRingCat.of S)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

/-- Scalar extension on the tensor product formed with the supplied algebra structure. -/
def tensorFunctor (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    ModuleCat.{u} R ⥤ ModuleCat.{u} S where
  obj M := GLCAffineLocalizedBaseChange.Over (S := S) M
  map {M N} b := ModuleCat.ofHom (X := GLCAffineLocalizedBaseChange.Over (S := S) M)
    (Y := GLCAffineLocalizedBaseChange.Over (S := S) N)
    (AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) b.hom)
  map_id M := by
    apply ModuleCat.hom_ext
    apply AlgebraTensorModule.ext
    intro s m
    rfl
  map_comp b d := by
    apply ModuleCat.hom_ext
    apply AlgebraTensorModule.ext
    intro s m
    rfl

theorem tensorFunctor_tmul {M N : ModuleCat.{u} R} (b : M ⟶ N) (s : S) (m : M) :
    (tensorFunctor R S).map b (s ⊗ₜ[R] m) = s ⊗ₜ[R] b m := rfl

/-- Naturality of the canonical morphism before applying the sheaf adjunction. -/
theorem toPush_natural {M N : ModuleCat.{u} R} (b : M ⟶ N) :
    (tildeFunctor R).map b ≫ toPush (S := S) N =
      toPush (S := S) M ≫ (push F).map ((tildeFunctor S).map ((tensorFunctor R S).map b)) := by
  apply hom_ext_of_numerator M
  intro m
  change
    (toPush (S := S) N).val.app (op (⊤ : (AR).Opens))
      (((tildeFunctor R).map b).val.app (op (⊤ : (AR).Opens)) (numerator M ⊤ m)) =
    ((tildeFunctor S).map ((tensorFunctor R S).map b)).val.app (op (⊤ : (AS).Opens))
      ((toPush (S := S) M).val.app (op (⊤ : (AR).Opens)) (numerator M ⊤ m))
  have hn {A : Type u} [CommRing A] {L K : ModuleCat.{u} A}
      (c : L ⟶ K) (x : L) :
      ((tildeFunctor A).map c).val.app (op (⊤ : (Spec (CommRingCat.of A)).Opens))
        (numerator L ⊤ x) = numerator K ⊤ (c x) :=
    GLCAffineTildeMap.onSections_const c.hom ⊤ x 1 (fun _ _ => Submonoid.one_mem _)
  rw [hn b m, toPush_numerator, toPush_numerator]
  symm
  exact (hn ((tensorFunctor R S).map b) ((1 : S) ⊗ₜ[R] m)).trans
    (congrArg (numerator ((tensorFunctor R S).obj N) ⊤) (tensorFunctor_tmul b 1 m))

/-- The actual affine pullback comparison commutes with every module morphism. -/
theorem pullToTensor_natural {M N : ModuleCat.{u} R} (b : M ⟶ N) :
    (pull F).map ((tildeFunctor R).map b) ≫ pullToTensor (S := S) N =
      pullToTensor (S := S) M ≫ (tildeFunctor S).map ((tensorFunctor R S).map b) := by
  apply ((SheafOfModules.pullbackPushforwardAdjunction (ringMap F)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  let e := SheafOfModules.pullbackPushforwardAdjunction (ringMap F)
  change (tildeFunctor R).map b ≫ e.homEquiv (tilde N) _
        (pullToTensor (S := S) N) =
    e.homEquiv (tilde M) _ (pullToTensor (S := S) M) ≫ _
  rw [pullToTensor_transpose, pullToTensor_transpose]
  exact toPush_natural b

/-- The canonical affine pullback isomorphism, bundled as a natural isomorphism. -/
def pullToTensorNatIso :
    tildeFunctor R ⋙ pull F ≅ tensorFunctor R S ⋙ tildeFunctor S :=
  NatIso.ofComponents (fun M => by
    letI := pullToTensor_isIso (S := S) M
    exact asIso (pullToTensor (S := S) M))
    (by
      intro M N b
      change (pull F).map ((tildeFunctor R).map b) ≫ pullToTensor (S := S) N =
        pullToTensor (S := S) M ≫ (tildeFunctor S).map ((tensorFunctor R S).map b)
      exact pullToTensor_natural (S := S) b)

theorem pullToTensorNatIso_hom_app (M : ModuleCat.{u} R) :
    (pullToTensorNatIso (R := R) (S := S)).hom.app M = pullToTensor (S := S) M := rfl

end
end GLCAffinePullbackNatural
