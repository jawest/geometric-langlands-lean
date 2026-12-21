import GLCAmitsurModuleCategory
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.Localization
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! Flat and faithfully flat scalar extension on actual complexes. This
uses the tensor functor underlying the previously checked Amitsur coaction,
not a derived descent assertion. -/

open CategoryTheory CategoryTheory.Limits TensorProduct
open scoped TensorProduct
namespace GLCFaithfullyFlatComplex
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- The underlying B-module of an Amitsur coaction. -/
def forgetCoaction : GLCAmitsurModuleCategory.Coact A B ⥤ ModuleCat.{u} B where
  obj P := ModuleCat.of B P.carrier
  map f := ModuleCat.ofHom f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Tensor scalar extension, retaining the same tensor as in ordinary
faithfully flat descent. -/
def extend : ModuleCat.{u} A ⥤ ModuleCat.{u} B :=
  GLCAmitsurModuleCategory.extend A B ⋙ forgetCoaction A B

theorem extend_map {X Y : ModuleCat.{u} A} (f : X ⟶ Y)
    (z : B ⊗[A] X) :
    (extend A B).map f z = f.hom.lTensor B z :=
  rfl

instance extend_additive : (extend A B).Additive where
  map_add := by
    intro X Y f g
    apply ModuleCat.hom_ext
    change AlgebraTensorModule.lTensor B B (f.hom + g.hom) =
      AlgebraTensorModule.lTensor B B f.hom + AlgebraTensorModule.lTensor B B g.hom
    exact map_add _ _ _

section Flat
variable [flat : Module.Flat A B]

theorem exact_map (S : ShortComplex (ModuleCat.{u} A)) (hS : S.Exact) :
    (S.map (extend A B)).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
  change Function.Exact (S.f.hom.lTensor B) (S.g.hom.lTensor B)
  exact Module.Flat.lTensor_exact B hS

theorem mono_map {X Y : ModuleCat.{u} A} (f : X ⟶ Y) [Mono f] :
    Mono ((extend A B).map f) := by
  rw [ModuleCat.mono_iff_injective]
  change Function.Injective (f.hom.lTensor B)
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := B) f.hom
    ((ModuleCat.mono_iff_injective f).mp inferInstance)

omit [Module.Flat A B] in
theorem epi_map {X Y : ModuleCat.{u} A} (f : X ⟶ Y) [Epi f] :
    Epi ((extend A B).map f) := by
  rw [ModuleCat.epi_iff_surjective]
  change Function.Surjective (f.hom.lTensor B)
  exact LinearMap.lTensor_surjective B ((ModuleCat.epi_iff_surjective f).mp inferInstance)

theorem preserves_kernel {X Y : ModuleCat.{u} A} (f : X ⟶ Y) :
    PreservesLimit (parallelPair f 0) (extend A B) := by
  let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hS : S.Exact := S.exact_of_f_is_kernel (kernelIsKernel f)
  letI : Mono ((S.map (extend A B)).f) := mono_map A B (kernel.ι f)
  apply preservesLimit_of_preserves_limit_cone (kernelIsKernel f)
  exact (isLimitMapConeForkEquiv' (extend A B) (kernel.condition f)).symm
    (exact_map A B S hS).fIsKernel

theorem preserves_cokernel {X Y : ModuleCat.{u} A} (f : X ⟶ Y) :
    PreservesColimit (parallelPair f 0) (extend A B) := by
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.Exact := S.exact_of_g_is_cokernel (cokernelIsCokernel f)
  letI : Epi ((S.map (extend A B)).g) := epi_map A B (cokernel.π f)
  apply preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f)
  exact (isColimitMapCoconeCoforkEquiv' (extend A B) (cokernel.condition f)).symm
    (exact_map A B S hS).gIsCokernel

instance extend_homology : (extend A B).PreservesHomology where
  preservesKernels := by intro X Y f; exact preserves_kernel A B f
  preservesCokernels := by intro X Y f; exact preserves_cokernel A B f

attribute [local instance] HasDerivedCategory.standard
abbrev chainExtend := (extend A B).mapHomologicalComplex (ComplexShape.up ℤ)

include flat in
theorem preserves_quasi {K L : CochainComplex (ModuleCat.{u} A) ℤ}
    (f : K ⟶ L) [QuasiIso f] : QuasiIso ((chainExtend A B).map f) :=
  HomologicalComplex.quasiIso_map_of_preservesHomology f (extend A B)

/-- The induced functor on the actual localization at quasi-isomorphisms. -/
def derivedExtend :=
  (extend A B).mapHomologicalComplexUpToQuasiIso (ComplexShape.up ℤ)

def localizationSquare :=
  (extend A B).mapHomologicalComplexUpToQuasiIsoFactors (ComplexShape.up ℤ)

end Flat

section Faithful
variable [Module.FaithfullyFlat A B]

theorem reflects_exact (S : ShortComplex (ModuleCat.{u} A))
    (hS : (S.map (extend A B)).Exact) : S.Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
  change Function.Exact (S.f.hom.lTensor B) (S.g.hom.lTensor B) at hS
  exact Module.FaithfullyFlat.lTensor_reflects_exact A B _ _ hS

instance extend_reflects_iso : (extend A B).ReflectsIsomorphisms where
  reflects f hf := by
    apply (ConcreteCategory.isIso_iff_bijective f).mpr
    have he := (ConcreteCategory.isIso_iff_bijective ((extend A B).map f)).mp hf
    change Function.Bijective (f.hom.lTensor B) at he
    exact ⟨(Module.FaithfullyFlat.lTensor_injective_iff_injective A B f.hom).mp he.1,
      (Module.FaithfullyFlat.lTensor_surjective_iff_surjective A B f.hom).mp he.2⟩

theorem reflects_quasi {K L : CochainComplex (ModuleCat.{u} A) ℤ}
    (f : K ⟶ L) : QuasiIso ((chainExtend A B).map f) ↔ QuasiIso f :=
  HomologicalComplex.quasiIso_map_iff_of_preservesHomology f (extend A B)

end Faithful
end
end GLCFaithfullyFlatComplex

namespace GLCFaithfullyFlatComplex
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open CategoryTheory CategoryTheory.Limits
open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable [Module.FaithfullyFlat A B]

/-- On strict chain maps, the induced functor reflects invertibility in
the localization, by exactness and faithful flatness. -/
theorem derived_reflects_Q {K L : CochainComplex (ModuleCat.{u} A) ℤ}
    (f : K ⟶ L) (h : IsIso ((derivedExtend A B).map (Q.map f))) : IsIso (Q.map f) := by
  have h' : IsIso (Q.map ((chainExtend A B).map f)) :=
    (NatIso.isIso_map_iff (localizationSquare A B) f).mp h
  have hq : QuasiIso ((chainExtend A B).map f) :=
    (HomologicalComplexUpToQuasiIso.isIso_Q_map_iff_mem_quasiIso _).mp h'
  letI := (reflects_quasi A B f).mp hq
  infer_instance

/-- Every arrow of the actual ordinary derived category is isomorphic
as an arrow to the localization of a genuine cochain map. -/
theorem arrow_of_chain {X Y : DerivedCategory (ModuleCat.{u} A)} (f : X ⟶ Y) :
    ∃ (K L : CochainComplex (ModuleCat.{u} A) ℤ) (g : K ⟶ L),
      Nonempty (Arrow.mk (Q.map g) ≅ Arrow.mk f) := by
  let F := Qh (C := ModuleCat.{u} A)
  obtain ⟨⟨⟨K⟩, ⟨L⟩, g⟩, ⟨e⟩⟩ : ∃ a : Arrow _,
      Nonempty (F.mapArrow.obj a ≅ Arrow.mk f) :=
    ⟨F.mapArrow.objPreimage (Arrow.mk f), ⟨F.mapArrow.objObjPreimageIso (Arrow.mk f)⟩⟩
  obtain ⟨a, rfl⟩ := (HomotopyCategory.quotient (ModuleCat.{u} A) (ComplexShape.up ℤ)).map_surjective g
  let E := quotientCompQhIso (ModuleCat.{u} A)
  let j : Arrow.mk (F.map ((HomotopyCategory.quotient _ _).map a)) ≅ Arrow.mk (Q.map a) :=
    Arrow.isoMk (E.app K) (E.app L) (E.hom.naturality a).symm
  exact ⟨K, L, a, ⟨j.symm ≪≫ e⟩⟩

/-- Faithfully flat scalar extension is conservative on all ordinary
derived-category arrows, not just chosen chain representatives. -/
instance derived_reflects_iso : (derivedExtend A B).ReflectsIsomorphisms where
  reflects f hf := by
    obtain ⟨K, L, g, ⟨e⟩⟩ := arrow_of_chain A f
    have h : IsIso ((derivedExtend A B).map (Q.map g)) :=
      ((MorphismProperty.isomorphisms _).arrow_iso_iff
        ((derivedExtend A B).mapArrow.mapIso e)).mpr hf
    exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff e).mp (derived_reflects_Q A B g h)

end
end GLCFaithfullyFlatComplex

namespace GLCFaithfullyFlatComplex
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
open CategoryTheory TensorProduct
open scoped TensorProduct ChangeOfRings
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- Mathlib's restriction attaches the A-action via the ring map. It is
canonically the same A-module as the given algebra B. -/
def scalarFactor : B ≃ₗ[A] (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := Algebra.smul_def r x

def compareAt (M : ModuleCat.{u} A) :
    (extend A B).obj M ≃ₗ[B] (ModuleCat.extendScalars (algebraMap A B)).obj M where
  toAddEquiv := (TensorProduct.congr (scalarFactor A B) (LinearEquiv.refl A M)).toAddEquiv
  map_smul' b z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a m => rfl
    | add x y hx hy =>
      change (TensorProduct.congr (scalarFactor A B) (LinearEquiv.refl A M)).toAddEquiv (b • (x+y)) =
        (RingHom.id B) b • (TensorProduct.congr (scalarFactor A B) (LinearEquiv.refl A M)).toAddEquiv (x+y)
      rw [smul_add, map_add, map_add, smul_add]
      exact congrArg₂ (· + ·) hx hy

theorem compare_tmul (M : ModuleCat.{u} A) (b : B) (x : M) :
    compareAt A B M (b ⊗ₜ[A] x) = b ⊗ₜ[A,algebraMap A B] x :=
  rfl

/-- Compare the actual extension of scalars functor in pinned Mathlib
with the tensor functor carrying our ordinary Amitsur coaction. -/
def standardCompare : extend A B ≅ ModuleCat.extendScalars (algebraMap A B) :=
  NatIso.ofComponents (fun M => (compareAt A B M).toModuleIso) (by
    intro M N f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b x => rfl
    | add x y hx hy =>
      change compareAt A B N ((extend A B).map f (x+y)) =
        (ModuleCat.extendScalars (algebraMap A B)).map f (compareAt A B M (x+y))
      rw [map_add, map_add, map_add, map_add]
      exact congrArg₂ (· + ·) hx hy)

end
end GLCFaithfullyFlatComplex

namespace GLCFaithfullyFlatComplex
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open CategoryTheory CategoryTheory.Limits
open DerivedCategory
attribute [local instance] HasDerivedCategory.standard
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
abbrev standardExtension : ModuleCat.{u} A ⥤ ModuleCat.{u} B :=
  ModuleCat.extendScalars (algebraMap A B)
local notation "E" => standardExtension A B

theorem standard_additive : (E).Additive :=
  Functor.additive_of_iso (F := extend A B) (standardCompare A B)
attribute [local instance] standard_additive

theorem standard_homology [Module.Flat A B] : (E).PreservesHomology where
  preservesKernels := by
    intro X Y f
    letI := preserves_kernel A B f
    exact preservesLimit_of_natIso _ (standardCompare A B)
  preservesCokernels := by
    intro X Y f
    letI := preserves_cokernel A B f
    exact preservesColimit_of_natIso _ (standardCompare A B)
attribute [local instance] standard_homology

def standardDerived [Module.Flat A B] :
    DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B) :=
  (E).mapHomologicalComplexUpToQuasiIso (ComplexShape.up ℤ)

/-- The two induced functors on the ordinary derived categories are
canonically isomorphic, via their actual chain-level comparison. -/
def derivedComparison [Module.Flat A B] :
    derivedExtend A B ≅ standardDerived A B := by
  letI : Localization.Lifting (Q (C := ModuleCat.{u} A))
      (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))
      (chainExtend A B ⋙ Q (C := ModuleCat.{u} B)) (derivedExtend A B) := ⟨localizationSquare A B⟩
  letI : Localization.Lifting (Q (C := ModuleCat.{u} A))
      (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))
      ((E).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q (C := ModuleCat.{u} B)) (standardDerived A B) :=
    ⟨(E).mapHomologicalComplexUpToQuasiIsoFactors (ComplexShape.up ℤ)⟩
  exact Localization.liftNatIso (Q (C := ModuleCat.{u} A))
    (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ)) _ _ _ _
    (isoWhiskerRight (NatIso.mapHomologicalComplex (standardCompare A B) (ComplexShape.up ℤ)) Q)

theorem standard_conservative [Module.FaithfullyFlat A B] :
    (standardDerived A B).ReflectsIsomorphisms where
  reflects f hf := by
    haveI : IsIso ((derivedExtend A B).map f) :=
      (NatIso.isIso_map_iff (derivedComparison A B) f).mpr hf
    exact (derived_reflects_iso A B).reflects f

end
end GLCFaithfullyFlatComplex

namespace GLCFaithfullyFlatComplex
noncomputable section
open CategoryTheory TensorProduct
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

local notation "Z" => ModuleCat.of ℤ ℤ
def double : Z ⟶ Z := 𝟙 Z + 𝟙 Z

theorem double_not_iso : ¬ IsIso double := by
  intro h
  letI := h
  have hs := (ModuleCat.epi_iff_surjective double).mp (show Epi double from inferInstance)
  obtain ⟨n, hn⟩ := hs (1 : ℤ)
  let m : ℤ := n
  have hm : m + m = 1 := hn
  omega

theorem rational_double_iso : IsIso ((extend ℤ ℚ).map double) := by
  rw [double, (extend ℤ ℚ).map_add, (extend ℤ ℚ).map_id]
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let e := LinearEquiv.smulOfNeZero ℚ (ℚ ⊗[ℤ] ℤ) (2 : ℚ) (by norm_num)
  have he : ∀ z : ℚ ⊗[ℤ] ℤ, e z = z+z := by
    intro z
    change (2 : ℚ) • z = z+z
    rw [two_smul]
  convert e.bijective using 1
  funext z
  exact (he z).symm

theorem mod_two_double_zero : (extend ℤ (ZMod 2)).map double = 0 := by
  rw [double, (extend ℤ (ZMod 2)).map_add, (extend ℤ (ZMod 2)).map_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change z+z=0
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

theorem rational_not_faithful_flat : ¬ Module.FaithfullyFlat ℤ ℚ := by
  intro h
  letI := h
  letI := rational_double_iso
  exact double_not_iso (isIso_of_reflects_iso double (extend ℤ ℚ))

end
end GLCFaithfullyFlatComplex
