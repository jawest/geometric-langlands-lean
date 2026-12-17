import GLCProjectiveSourceForms
import GLCProjectiveSourceSquare
import GLCProjectiveRGammaProjective

/-! The comparison on the ordinary pushed complex and its resolution, then on actual sections. Taking the inverse image of the terminal open is definitional. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Original
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open Augmentation RGamma AlgebraicGeometry TwoChart DerivedCategory
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] bound original_bound
variable (k : Type u) [Field k] (p : ℕ) [NeZero p] [CharP k p]
local notation "Z" => model k
local notation "P" => Global.power k p
local notation "U₀" => Pushed.chart k Side.zero
local notation "U₁" => Pushed.chart k Side.infinity

def ordinary : (onComplex (P).base).obj (original k p) ≅ Augmentation.pushed k p :=
  compareInput (P).base U₀ U₁ (differential k p) (pushed_differential k p)

def resolutionIso : (onComplex (P).base).obj (replacement k p) ≅ resolved k p :=
  compareTotal (P).base U₀ U₁ (differential k p) (pushed_differential k p)

theorem resolution_square :
    (ordinary k p).hom ≫ Augmentation.comparison k p =
      (onComplex (P).base).map (augment k p) ≫ (resolutionIso k p).hom :=
  compare_square (P).base U₀ U₁ (differential k p) (pushed_differential k p)

abbrev gammaLine := gamma (Z).carrier
local notation "Γ₀" => gammaLine k

def sectionsInput : (Γ₀).obj (original k p) ≅ (Γ₀).obj (Augmentation.pushed k p) :=
  by
    let e := (Γ₀).mapIso (ordinary k p)
    exact e

def sectionsTotal : (Γ₀).obj (replacement k p) ≅ (Γ₀).obj (resolved k p) :=
  by
    let e := (Γ₀).mapIso (resolutionIso k p)
    exact e

theorem sections_square :
    (sectionsInput k p).hom ≫ (Γ₀).map (Augmentation.comparison k p) =
      (Γ₀).map (augment k p) ≫ (sectionsTotal k p).hom := by
  have e := congrArg (Γ₀).map (resolution_square k p)
  rw [(Γ₀).map_comp, (Γ₀).map_comp] at e
  exact e

def signedChain : (Γ₀).obj (replacement k p) ≅
    window ((DeRham.total k).map (forgetK k)) :=
  sectionsTotal k p ≪≫ deRhamIso k p

theorem chain_square :
    (sectionsInput k p).hom ≫ (Γ₀).map (Augmentation.comparison k p) ≫ (deRhamIso k p).hom =
      (Γ₀).map (augment k p) ≫ (signedChain k p).hom := by
  rw [← Category.assoc, sections_square, Category.assoc]
  rfl

end
end GLC1.ProjectiveLine.Cartier.Original
