import GLCAffineCartierPairLine
import GLCAffinePullbackNatural
import GLCSchemeModuleComposition
import Mathlib.RingTheory.Localization.BaseChange

/-!
# From the supplied Cartier charts to sheaf restrictions

The common Laurent module uses the zero chart's frame. The infinity chart
acts on that module through the inverted algebra map. In each frame we
compute the transpose on all numerators, so the isomorphisms remember
the given matching data.
-/

open CategoryTheory Opposite AlgebraicGeometry ModuleCat Polynomial TensorProduct
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineOperator
open GLCAffineTildeFunctor GLCAffineTildeHomUnique GLCAffineTildeBaseChangeMap
open GLCAffinePullbackNatural GLCAffinePullbackHom
namespace GLCAffineCartier.Geometry
open Punctured TwoChart
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

section
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
local notation "F" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "res" => ModuleCat.restrictScalars (algebraMap R S)

private theorem affine_compare (M : ModuleCat.{u} R) (N : ModuleCat.{u} S)
    (T : Submonoid R) [IsLocalization T S] (f : M →ₗ[R] (res).obj N)
    [IsLocalizedModule T f] :
    ∃ e : (pull F).obj (tilde M) ≅ tilde N, ∀ m : M,
      ((schemeAdj F).homEquiv _ _ e.hom).val.app (op ⊤) (numerator M ⊤ m) =
        numerator N ⊤ (f m) := by
  letI : IsScalarTower R S ↑((res).obj N) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let h := IsLocalizedModule.isBaseChange T S f
  let d : (tensorFunctor R S).obj M ≅ N := h.equiv.toModuleIso
  refine ⟨pullToTensorNatIso.app M ≪≫ (tildeFunctor S).mapIso d, fun m => ?_⟩
  change ((schemeAdj F).homEquiv _ _
    (pullToTensor (S := S) M ≫ (tildeFunctor S).map d.hom)).val.app _ _ = _
  rw [Adjunction.homEquiv_naturality_right]
  have ht : (schemeAdj F).homEquiv _ _ (pullToTensor (S := S) M) = toPush M :=
    pullToTensor_transpose M
  rw [ht]
  change ((tildeFunctor S).map d.hom).val.app (op ⊤)
    ((toPush (S := S) M).val.app (op ⊤) (numerator M ⊤ m)) = _
  rw [toPush_numerator]
  have hd : d.hom ((1 : S) ⊗ₜ[R] m) = f m :=
    (h.equiv_tmul 1 m).trans (one_smul S _)
  exact (GLCAffineTildeMap.onSections_const d.hom.hom ⊤ ((1 : S) ⊗ₜ[R] m) 1
    (fun _ _ => Submonoid.one_mem _)).trans (congrArg (numerator N ⊤) hd)

end

variable {k : Type u} [Field k]
local notation "B" => AwayX k
local notation "j" => algebraMap k[X] (AwayX k)
local notation "Sₓ" => Submonoid.powers (X : k[X])

def chartValue (C : Chart (baseOpen k)) : C.affine →ₗ[k[X]] C.overlap.obj :=
  ((downstairs k).ι.map C.frame.inv).hom.comp (LocalizedModule.mkLinearMap Sₓ C.affine)

theorem chart_localized (C : Chart (baseOpen k)) : IsLocalizedModule Sₓ (chartValue C) :=
  IsLocalizedModule.of_linearEquiv Sₓ (LocalizedModule.mkLinearMap Sₓ C.affine)
    ((downstairs k).ι.mapIso C.frame.symm).toLinearEquiv

def laurentModule (C : Chart (baseOpen k)) : ModuleCat.{u} B := by
  letI : Local k C.overlap.obj := C.overlap.property
  letI : Module B C.overlap.obj :=
    IsLocalizedModule.module Sₓ (LinearMap.id : C.overlap.obj →ₗ[k[X]] C.overlap.obj)
  exact ModuleCat.of B C.overlap.obj

private theorem chart_compare (C : Chart (baseOpen k)) (N : ModuleCat.{u} B)
    (ρ : B ≃+* B) (e : C.overlap.obj ≃+ N)
    (h : ∀ a : k[X], ∀ x, e (a • x) = ρ (j a) • e x) :
    let g := Spec.map (CommRingCat.ofHom (ρ.toRingHom.comp (j)))
    ∃ d : (pull g).obj (tilde C.affine) ≅ tilde N, ∀ x : C.affine,
      ((schemeAdj g).homEquiv _ _ d.hom).val.app (op ⊤) (numerator C.affine ⊤ x) =
        numerator N ⊤ (e (chartValue C x)) := by
  let φ := ρ.toRingHom.comp (j)
  have hloc := (IsLocalization.isLocalization_iff_of_ringEquiv Sₓ ρ).mp inferInstance
  letI := φ.toAlgebra
  letI : IsLocalization Sₓ B := hloc
  let l : C.overlap.obj ≃ₗ[k[X]] (ModuleCat.restrictScalars φ).obj N :=
    { e with map_smul' := h }
  letI := chart_localized C
  letI := IsLocalizedModule.of_linearEquiv Sₓ (chartValue C) l
  exact affine_compare C.affine N Sₓ (l.toLinearMap.comp (chartValue C))

def zeroMap (k : Type u) [Field k] : Spec (.of (AwayX k)) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap k[X] (AwayX k)))

def infinityMap (k : Type u) [Field k] : Spec (.of (AwayX k)) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom ((inversion k).comp (algebraMap k[X] (AwayX k))))

variable (P : Modules k)
local notation "N₀" => laurentModule P.zero

def reverseChange : P.infinity.overlap.obj ≃+ P.zero.overlap.obj :=
  let a : Change P.infinity.overlap P.zero.overlap := P.backward
  let b : Change P.zero.overlap P.infinity.overlap := P.forward
  { a.hom with invFun := b.hom, left_inv := P.right, right_inv := P.left }

/-- Restriction to the punctured zero chart, with the prescribed frame. -/
theorem zero_comparison :
    ∃ d : (pull (zeroMap k)).obj (tilde P.zero.affine) ≅ tilde N₀,
      ∀ x : P.zero.affine, ((schemeAdj (zeroMap k)).homEquiv _ _ d.hom).val.app (op ⊤)
        (numerator P.zero.affine ⊤ x) = numerator N₀ ⊤ (chartValue P.zero x) :=
  chart_compare P.zero N₀ (RingEquiv.refl _) (AddEquiv.refl _) fun a x =>
    (act_polynomial P.zero.overlap.property a x).symm

/-- Restriction to the opposite chart includes the given inverse transition. -/
theorem infinity_comparison :
    ∃ d : (pull (infinityMap k)).obj (tilde P.infinity.affine) ≅ tilde N₀,
      ∀ x : P.infinity.affine, ((schemeAdj (infinityMap k)).homEquiv _ _ d.hom).val.app (op ⊤)
        (numerator P.infinity.affine ⊤ x) =
          numerator N₀ ⊤ (reverseChange P (chartValue P.infinity x)) := by
  let σ : B ≃+* B := { inversion k with
    invFun := inversion k
    left_inv := inversion_involutive k
    right_inv := inversion_involutive k }
  exact chart_compare P.infinity N₀ σ (reverseChange P)
    (show Change P.infinity.overlap P.zero.overlap from P.backward).scalar

end
end GLCAffineCartier.Geometry
