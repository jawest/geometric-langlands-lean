import GLCSpectralGammaTriangle

/-! # Linear period powers on cohomology and their naturality -/

open CategoryTheory
open scoped Polynomial TensorProduct
open LaurentPolynomial
namespace GLCSpectral.Koszul.Telescope
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {i : ℤ}

open HomologicalComplex
variable (C : Data k V)

theorem cls_add (z w : Z C i) : cls C (z+w) = cls C z + cls C w := map_add _ _ _
theorem cls_smul (c : k) (z : Z C i) : cls C (c • z) = c • cls C z := map_smul _ _ _
theorem read_add (z w : Z C i) : readZ C (z+w) = readZ C z + readZ C w := by
  rw [readZ,map_add]; rfl
theorem read_smul (c : k) (z : Z C i) : readZ C (c • z) = c • readZ C z := by
  rw [readZ,map_smul]; rfl

def powerLinear (i : ℤ) (n : ℕ) : H C i →ₗ[k] H C (i+2*n) where
  toFun := powerH C n
  map_add' x y := by
    obtain ⟨z,rfl⟩ := cls_surjective C i x
    obtain ⟨w,rfl⟩ := cls_surjective C i y
    rw [← cls_add,powerH_cls,powerH_cls,powerH_cls,← cls_add]
    apply congrArg (cls C)
    apply read_injective
    rw [read_power,read_add,map_add,read_add,read_power,read_power]
  map_smul' c x := by
    obtain ⟨z,rfl⟩ := cls_surjective C i x
    change powerH C n (c • cls C z) = c • powerH C n (cls C z)
    rw [← cls_smul,powerH_cls,powerH_cls,← cls_smul]
    apply congrArg (cls C)
    apply read_injective
    rw [read_power,read_smul,map_smul,read_smul,read_power]

/-- Multiplication by the homogeneous degree-two variable on cohomology. -/
abbrev periodH (i : ℤ) : H C i →ₗ[k] H C (i+2) := powerLinear C i 1

def Periodic : Prop := ∀ j, Function.Bijective (periodH C j)

theorem power_natural {B : Data k W} (f : Morph C B) (n : ℕ) (x : H C i) :
    onH f (i+2*n) (powerH C n x) = powerH B n (onH f i x) := by
  obtain ⟨z,rfl⟩ := cls_surjective C i x
  simp only [onH,powerH_cls,cls_map]
  apply congrArg (cls B)
  apply read_injective
  rw [read_map,read_power,power_map,read_power,read_map]

theorem hom_bijective {X Y : ModuleCat.{u} k} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective f.hom := by
  constructor
  · intro h
    exact ⟨(ModuleCat.mono_iff_injective f).mp inferInstance,
      (ModuleCat.epi_iff_surjective f).mp inferInstance⟩
  · intro h
    haveI : Mono f := (ModuleCat.mono_iff_injective f).mpr h.1
    haveI : Epi f := (ModuleCat.epi_iff_surjective f).mpr h.2
    exact isIso_of_mono_of_epi f

theorem periodic_iff_iso :
    Periodic C ↔ ∀ j, IsIso (ModuleCat.ofHom (periodH C j)) :=
  forall_congr' (fun _ => (hom_bijective _).symm)

theorem qis_onH {B : Data k W} (f : Morph C B) :
    QuasiIso (induced f) ↔ ∀ j, Function.Bijective (onH f j) := by
  rw [quasiIso_iff]
  apply forall_congr'
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap,hom_bijective]

end
end GLCSpectral.Koszul.Telescope
