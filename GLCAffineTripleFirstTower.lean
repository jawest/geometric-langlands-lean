import GLCAffineTripleScalar
import GLCAffinePullbackTowerPaths

/-! The scalar tower along the first leg of the 12 face of the affine triple overlap. -/

open CategoryTheory Opposite AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineTripleOverlap
open GLCAffineTripleScalar GLCAffinePullbackCoherence GLCAffinePullbackTower
open GLCAffineTildeFunctor GLCAffineTildeHomUnique GLCAffineTildeBaseChangeMap GLCAffinePullbackHom
namespace GLCAffineTripleFirstTower
noncomputable section
universe u
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 150000
local notation "C" => (B ⊗[A] B)
local notation "TR" => SlotRing A B Slot.first

/-- The outer change of rings is exactly the tensor inclusion for the 12 face. -/
instance face₁₂Algebra : Algebra C TR :=
  (show C →+* TR from (ring₁₂ A B).toRingHom).toAlgebra

instance firstTower : IsScalarTower B C TR :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem face₁₂_algebraMap (c : C) :
    (algebraMap C TR c : C ⊗[A] B) = ring₁₂ A B c := rfl

theorem face₁₂_eq_spec :
    pair₁₂ A B = Spec.map (CommRingCat.ofHom (algebraMap C TR)) := rfl

theorem first_eq_spec :
    GLCAffineOverlapScheme.first A B = Spec.map (CommRingCat.ofHom (algebraMap B C)) := by
  unfold GLCAffineOverlapScheme.first
  congr 1

local notation "fMap" => Spec.map (CommRingCat.ofHom (algebraMap B C))
local notation "gMap" => Spec.map (CommRingCat.ofHom (algebraMap C TR))
local notation "kMap" => Spec.map (CommRingCat.ofHom (algebraMap B TR))
variable (P : ModuleCat.{u} B)
local notation "MC" => GLCAffineLocalizedBaseChange.Over (S := C) P
local notation "MT" => GLCAffineLocalizedBaseChange.Over (S := TR)
local notation "CANCEL" => cancelTensor (S := C) (T := TR) P

/-- The actual comparison of the iterated and direct pullback functors for this route. -/
def firstPullAlong :
    pull (GLCAffineOverlapScheme.first A B) ⋙ pull (pair₁₂ A B) ≅
      pull (endpoint A B Slot.first) :=
  pullAlong (g := pair₁₂ A B) (f := GLCAffineOverlapScheme.first A B) rfl

/-- The iterated numerator cancels to the direct numerator in the actual tower. -/
theorem cancel_first_numerator (p : P) :
    CANCEL ((1 : TR) ⊗ₜ[C] ((1 : C) ⊗ₜ[B] p)) = (1 : TR) ⊗ₜ[B] p := by
  rw [cancelTensor_tmul, one_smul]

/-- Applying tensor cancellation as a sheaf morphism sends the iterated
global numerator to the direct one. -/
theorem cancel_first_sheaf_numerator (p : P) :
    topApply (sheafIso CANCEL).hom
        (numerator (MT MC) ⊤ ((1 : TR) ⊗ₜ[C] ((1 : C) ⊗ₜ[B] p))) =
      numerator (MT P) ⊤ ((1 : TR) ⊗ₜ[B] p) := by
  exact (sheafIso_const CANCEL ⊤ _ 1 (fun _ _ => Submonoid.one_mem _)).trans
    (congrArg (numerator (MT P) ⊤) (cancel_first_numerator A B P p))

/-- The transpose of the iterated route followed by tensor cancellation. -/
def viaFacePush : tilde P ⟶ (push gMap ⋙ push fMap).obj (tilde (MT P)) :=
  toPush (S := C) P ≫ (push fMap).map
    (toPush (S := TR) MC ≫ (push gMap).map (sheafIso CANCEL).hom)

/-- The iterated pullback route over the explicit first-slot scalar tower. -/
def viaFacePull : (pull fMap ⋙ pull gMap).obj (tilde P) ⟶ tilde (MT P) :=
  (pull gMap).map (pullToTensor (S := C) P) ≫
    (pullToTensor (S := TR) MC ≫ (sheafIso CANCEL).hom)

/-- The two affine fraction maps and cancellation compute the actual iterated transpose. -/
theorem viaFacePull_transpose :
    ((schemeAdj fMap).comp (schemeAdj gMap)).homEquiv (tilde P) (tilde (MT P))
      (viaFacePull A B P) = viaFacePush A B P :=
  iterated_pull_transpose (S := C) (T := TR) P

/-- The direct route into the very same iterated pushforward. -/
def directFacePush : tilde P ⟶ (push gMap ⋙ push fMap).obj (tilde (MT P)) :=
  toPush (S := TR) P ≫
    (pushAlong (specTower (R := B) (S := C) (T := TR))).hom.app (tilde (MT P))

/-- The iterated route sends every global numerator to the direct tensor numerator. -/
theorem viaFacePush_numerator (p : P) :
    topApply (viaFacePush A B P) (numerator P ⊤ p) =
      numerator (MT P) ⊤ ((1 : TR) ⊗ₜ[B] p) := by
  unfold viaFacePush
  let a := toPush (S := C) P
  let b := toPush (S := TR) MC
  let c := (sheafIso (cancelTensor (S := C) (T := TR) P)).hom
  let y : MC := (1 : C) ⊗ₜ[B] p
  let z : MT MC := (1 : TR) ⊗ₜ[C] y
  trans topApply c (numerator (MT MC) ⊤ z)
  · apply top_iter gMap fMap a b c
    · exact toPush_numerator (S := C) P p
    · exact toPush_numerator (S := TR) MC y
  · exact cancel_first_sheaf_numerator A B P p


/-- The canonical pullback of the first endpoint along face 12 agrees with
the two-step comparison followed by cancellation. -/
theorem firstFacePullbackComparison :
    (pull gMap).map (pullToTensor (S := C) P) ≫
        (pullToTensor (S := TR) MC ≫ (sheafIso CANCEL).hom) =
      (GLCAffinePullbackTower.pullAlong (specTower (R := B) (S := C) (T := TR))).hom.app
          (tilde P) ≫ pullToTensor (S := TR) P :=
  @GLCAffinePullbackTowerPaths.tower_path B C TR _ _ _ _
    (face₁₂Algebra A B) _ (firstTower A B) P

/-- In the named first-face pullback route, the two-step comparison is direct. -/
theorem firstFaceViaPull_eq :
    viaFacePull A B P =
      (GLCAffinePullbackTower.pullAlong (specTower (R := B) (S := C) (T := TR))).hom.app
          (tilde P) ≫ pullToTensor (S := TR) P := by
  unfold viaFacePull
  exact firstFacePullbackComparison A B P

end
end GLCAffineTripleFirstTower
