import GLCProjectiveCFrameGlue

/-! A lift of the reduced unit provides an affine frame inducing the prescribed reduction on the nose. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.CFrame
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart Cubic
open AFrame (LocallyLine leg leg_bijective leg_onto locally_pull)
variable {k : Type u} [Field k]
local notation "𝒪" X => SheafOfModules.unit (Scheme.ringCatSheaf X)
local notation "A" => (Base k)[X]
local notation "B" => LaurentPolynomial (Base k)
local notation "T" => Spec (CommRingCat.of A)
local notation "R" => Spec (CommRingCat.of k[X])
local notation "ι₀" => fiber k

variable {M : (Spec (CommRingCat.of ((Base k)[X]))).Modules}
  (r : (pull (fiber k)).obj M ≅ 𝒪 (Spec (CommRingCat.of k[X])))

def fromUnit (x : Sec M ⊤) : (𝒪 T) ⟶ M := M.unitHomEquiv.symm ((sectionsTop M).symm x)

theorem fromUnit_app (x : Sec M ⊤) (V : (T).Opens) (a : Γ(T,V)) :
    (fromUnit x).val.app (op V) a = a • rest le_top x := rfl

def patches (L : LocallyLine M) : GLCAffineCartier.Forms.Patches T where
  small V := ∃ U : (T).Opens, V ≤ U ∧ Nonempty ((pull U.ι).obj M ≅ 𝒪 U.toScheme)
  down h := by rintro ⟨U,e,u⟩; exact ⟨U,h.trans e,u⟩
  cover z := by
    obtain ⟨U,h,e⟩ := L z
    exact ⟨U,h,U,le_rfl,e⟩

theorem frame_iso (L : LocallyLine M) (x : Sec M ⊤) (hx : value r ⊤ x = 1) :
    IsIso (fromUnit x) := by
  apply GLCAffineCartier.Signed.patch_iso (patches L)
  rintro V ⟨U,h,⟨e⟩⟩
  exact local_basis r U e V h _ (value_res r le_top x hx)

theorem reduction_eq (x : Sec M ⊤) (hx : value r ⊤ x = 1) :
    fromUnit x ≫ leg ι₀ r = toPushUnit ι₀ := by
  let N := (push ι₀).obj (𝒪 R)
  apply (N.unitHomEquiv.trans (sectionsTop N)).injective
  change value r ⊤ ((fromUnit x).val.app (op ⊤) (1 : Γ(T,⊤))) =
    (toPushUnit ι₀).val.app (op ⊤) (1 : Γ(T,⊤))
  have h : rest (show (⊤ : (T).Opens) ≤ ⊤ from le_top) x = x :=
    (sectionsTop M).apply_symm_apply x
  rw [fromUnit_app, one_smul, h, hx, toPushUnit_app]
  exact (map_one (reduceOn _)).symm

def frame (L : LocallyLine M) : (𝒪 T) ≅ M :=
  letI := frame_iso r L (lifted r L).choose (lifted r L).choose_spec
  asIso (fromUnit (lifted r L).choose)

theorem frame_reduces (L : LocallyLine M) :
    (pull ι₀).map (frame r L).hom ≫ r.hom = (pullUnitIso ι₀).hom := by
  apply ((schemeAdj ι₀).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left]
  exact (reduction_eq r _ (lifted r L).choose_spec).trans (pullUnitIso_transpose ι₀).symm

end
end GLC1.ProjectiveLine.CFrame
