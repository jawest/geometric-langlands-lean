import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import GLCAmitsurWindowHom

/-! Simultaneous translation. The sign compensates for the shifted differentials. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex
open GLCAmitsurRoof GLCFoundations GLCAmitsurDG GLCAmitsurWord
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
namespace GLCAmitsurWindow
variable {A : Type u} [CommRing A]
variable (X Y : ZCh A)

def shiftMap (k d : ℤ) : Cochain X Y d →ₗ[A] Cochain (X⟦k⟧) (Y⟦k⟧) d where
  toFun x := (k*d).negOnePow • x.shift k
  map_add' x y := by rw [Cochain.shift_add,smul_add]
  map_smul' a x := by rw [Cochain.shift_smul,smul_comm]; rfl

theorem shift_bijective (k d : ℤ) : Function.Bijective (shiftMap X Y k d) := by
  let l := Cochain.rightShiftAddEquiv X Y d k (d-k) (sub_add_cancel d k)
  let r := Cochain.leftShiftAddEquiv X (Y⟦k⟧) (d-k) k d (sub_add_cancel d k)
  have h : Function.Bijective (fun x : Cochain X Y d =>
      (k*d + k*(k-1)/2).negOnePow • x.shift k) := by
    convert r.bijective.comp l.bijective using 1
    funext x
    exact (Cochain.leftShift_rightShift x k (d-k) (sub_add_cancel d k)).symm
  have t : Function.Bijective (fun x : Cochain X Y d => x.shift k) := by
    constructor
    · exact fun _ _ e => h.1 (congrArg (fun z => (k*d + k*(k-1)/2).negOnePow • z) e)
    · intro y
      obtain ⟨x,e⟩ := h.2 ((k*d + k*(k-1)/2).negOnePow • y)
      exact ⟨x, (MulAction.injective _ ) e⟩
  exact (MulAction.bijective (k*d).negOnePow).comp t

def bothShift (k : ℤ) :
    linearHomComplex A X Y ⟶ linearHomComplex A (X⟦k⟧) (Y⟦k⟧) where
  f d := ModuleCat.ofHom (shiftMap X Y k d)
  comm' := by
    intro i j hij
    change i+1=j at hij
    subst j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change Cochain X Y i at x
    symm
    change (k*(i+1)).negOnePow • (δ i (i+1) x).shift k =
      δ i (i+1) ((k*i).negOnePow • x.shift k)
    rw [δ_units_smul,Cochain.δ_shift,smul_smul,mul_add,mul_one,Int.negOnePow_add]

instance shift_iso (k : ℤ) : IsIso (bothShift X Y k) := by
  haveI (d : ℤ) : IsIso ((bothShift X Y k).f d) := by
    haveI : Mono ((bothShift X Y k).f d) :=
      (ModuleCat.mono_iff_injective _).mpr (shift_bijective X Y k d).1
    haveI : Epi ((bothShift X Y k).f d) :=
      (ModuleCat.epi_iff_surjective _).mpr (shift_bijective X Y k d).2
    exact isIso_of_mono_of_epi _
  exact HomologicalComplex.Hom.isIso_of_components _

end GLCAmitsurWindow
