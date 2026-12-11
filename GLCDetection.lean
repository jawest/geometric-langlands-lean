import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# GLC V §1.3: ordinary triangulated localization detection

In the geometric application, Γ models the right adjoint to the
inclusion of the supported subcategory, not pullback to the closed
substack. The endofunctors are the inclusion after Γ and the open
right adjoint after restriction. The localization triangle is an input.
-/

open CategoryTheory Limits ZeroObject
open CategoryTheory.Pretriangulated
set_option warningAsError true

namespace GLCDetection

variable {C Z U : Type*} [Category C] [Category Z] [Category U]
variable [HasShift C ℤ]

variable {Γ : C ⥤ Z} {incl : Z ⥤ C} {restrict : C ⥤ U} {push : U ⥤ C}
variable (ε : Γ ⋙ incl ⟶ 𝟭 C) (η : 𝟭 C ⟶ restrict ⋙ push)
variable (δ : restrict ⋙ push ⟶ (Γ ⋙ incl) ⋙ shiftFunctor C (1 : ℤ))

/-- The localization triangle at one object, with local cohomology
first, the object itself in the middle, and open localization last. -/
def localizationTriangle (X : C) : Triangle C :=
  Triangle.mk (ε.app X) (η.app X) (δ.app X)

/-- Naturality of all three structural maps gives a morphism of triangles. -/
def triangleMap {X Y : C} (f : X ⟶ Y) :
    localizationTriangle ε η δ X ⟶ localizationTriangle ε η δ Y where
  hom₁ := incl.map (Γ.map f)
  hom₂ := f
  hom₃ := push.map (restrict.map f)
  comm₁ := (ε.naturality f).symm
  comm₂ := (η.naturality f).symm
  comm₃ := (δ.naturality f).symm

variable [HasZeroObject C] [Preadditive C]
variable [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The outer images detect invertibility together. Neither detector need
reflect isomorphisms individually, and no adjoint needs to reflect them. -/
theorem isIso_iff (distinguished : ∀ X, localizationTriangle ε η δ X ∈ distTriang C)
    {X Y : C} (f : X ⟶ Y) : IsIso f ↔ IsIso (Γ.map f) ∧ IsIso (restrict.map f) := by
  constructor
  · intro h
    letI := h
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨hΓ, hU⟩
    letI := hΓ
    letI := hU
    let φ := triangleMap ε η δ f
    have h₁ : IsIso φ.hom₁ := by
      change IsIso (incl.map (Γ.map f))
      infer_instance
    have h₃ : IsIso φ.hom₃ := by
      change IsIso (push.map (restrict.map f))
      infer_instance
    exact isIso₂_of_isIso₁₃ φ (distinguished X) (distinguished Y) h₁ h₃

/-- Once the supported image is known to be invertible, only the open
restriction remains. This is the reduction used in GLC V §1.3.4. -/
theorem isIso_iff_on_open (distinguished : ∀ X, localizationTriangle ε η δ X ∈ distTriang C)
    {X Y : C} (f : X ⟶ Y) (hΓ : IsIso (Γ.map f)) :
    IsIso f ↔ IsIso (restrict.map f) :=
  (isIso_iff ε η δ distinguished f).trans
    ⟨And.right, fun hU => ⟨hΓ, hU⟩⟩

-- With no closed contribution and the identity open functor, the
-- required localization triangles really are distinguished.
example {X Y : C} (f : X ⟶ Y) [IsIso f] : IsIso f := by
  let zero : C ⥤ C := (Functor.const C).obj (0 : C)
  let e : zero ⋙ 𝟭 C ⟶ 𝟭 C := 0
  let n : 𝟭 C ⟶ (𝟭 C) ⋙ 𝟭 C := 𝟙 _
  let d : (𝟭 C) ⋙ 𝟭 C ⟶ (zero ⋙ 𝟭 C) ⋙ shiftFunctor C (1 : ℤ) := 0
  have h : ∀ W, localizationTriangle e n d W ∈ distTriang C :=
    fun W => contractible_distinguished₁ W
  exact (isIso_iff e n d h f).2 ⟨inferInstance, inferInstance⟩

end GLCDetection
