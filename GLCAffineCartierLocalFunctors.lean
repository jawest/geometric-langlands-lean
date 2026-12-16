import GLCAffineCartierRestriction

/-!
# Functorial restriction of the two affine Cartier categories

Package the horizontal-kernel localization isomorphism as a natural
isomorphism with values in the punctured downstairs category.
-/

open CategoryTheory Polynomial
namespace GLCAffineCartier.Punctured
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

variable (k : Type u) [Field k] (p : ℕ) [CharP k p] [NeZero p]
local notation "Sₓ" => Submonoid.powers (X : k[X])
local notation "E₀" => equivalence k p
local notation "E₁" => onOpen k p

def localBase (M : ModuleCat.{u} k[X]) : (downstairs k).FullSubcategory where
  obj := ModuleCat.of k[X] (LocalizedModule Sₓ M)
  property := local_target (LocalizedModule.mkLinearMap Sₓ M)

def baseOpen : ModuleCat.{u} k[X] ⥤ (downstairs k).FullSubcategory where
  obj := localBase k
  map {M N} f := ModuleCat.ofHom (X := (localBase k M).obj) (Y := (localBase k N).obj)
    (IsLocalizedModule.map Sₓ (LocalizedModule.mkLinearMap Sₓ M)
      (LocalizedModule.mkLinearMap Sₓ N) f.hom)
  map_id M := by
    apply (downstairs k).ι.map_injective
    apply ModuleCat.hom_ext
    exact IsLocalizedModule.map_id Sₓ (LocalizedModule.mkLinearMap Sₓ M)
  map_comp {M N R} f g := by
    apply (downstairs k).ι.map_injective
    apply ModuleCat.hom_ext
    exact IsLocalizedModule.map_comp' Sₓ (LocalizedModule.mkLinearMap Sₓ M)
      (LocalizedModule.mkLinearMap Sₓ N) (LocalizedModule.mkLinearMap Sₓ R) f.hom g.hom

def diffOpen : Differential k p ⥤ (upstairs k p).FullSubcategory where
  obj := onPuncture
  map f := punctureMap f
  map_id P := by
    apply (upstairs k p).ι.map_injective
    apply HorizontalHom.ext
    letI := chartMap_localization P
    exact IsLocalizedModule.map_id Sₓ (chartMap P).hom
  map_comp {P Q R} f g := by
    apply (upstairs k p).ι.map_injective
    apply HorizontalHom.ext
    letI := chartMap_localization P
    letI := chartMap_localization Q
    letI := chartMap_localization R
    exact IsLocalizedModule.map_comp' Sₓ (chartMap P).hom (chartMap Q).hom
      (chartMap R).hom f.hom g.hom

/-- Localizing the kernel is naturally isomorphic to taking the localized kernel. -/
def kernelIso : (E₀).inverse ⋙ baseOpen k ≅ diffOpen k p ⋙ (E₁).inverse :=
  NatIso.ofComponents (fun P => (downstairs k).isoMk (chartKernelEquiv P).toModuleIso)
    (by
      intro P Q f
      apply (downstairs k).ι.map_injective
      apply ModuleCat.hom_ext
      exact (chartKernel_natural f).symm)

theorem kernelIso_apply (P : Differential k p) (x : LocalizedModule Sₓ ((E₀).inverse.obj P)) :
    (downstairs k).ι.map ((kernelIso k p).hom.app P) x = chartKernelEquiv P x := rfl

end
end GLCAffineCartier.Punctured
