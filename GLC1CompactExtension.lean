import GLC1CompactLift

/-!
# GLC I §1.6: extension and comparison from compact objects

This is an ordinary categorical argument from the two relevant pieces
of an extension universal property. It does not construct Ind-completions
or prove that restriction on continuous DG functors has this property.
-/

open CategoryTheory
set_option warningAsError true

namespace GLC1.CompactExtension

variable {K C I Q : Type*} [Category K] [Category C] [Category I] [Category Q]

/-- Restrict functors satisfying `P` along the compact inclusion `j`.
In the application `P` is a continuity condition. -/
def restriction (j : K ⥤ C) (P : ObjectProperty (C ⥤ Q)) :
    P.FullSubcategory ⥤ (K ⥤ Q) :=
  P.ι ⋙ (whiskeringLeft K C Q).obj j

/-- Chosen extension of a single functor, with its comparison on the
compact-stage domain. Only this chosen object's existence is needed. -/
structure Extension (j : K ⥤ C) (P : ObjectProperty (C ⥤ I)) (F₀ : K ⥤ I) where
  functor : P.FullSubcategory
  restrictIso : j ⋙ functor.obj ≅ F₀

/-- Existence of an extension of the chosen compact-stage functor gives
an extension with a specified comparison, by choice. -/
noncomputable def chooseExtension {j : K ⥤ C} {P : ObjectProperty (C ⥤ I)}
    {F₀ : K ⥤ I} (h : ∃ L : P.FullSubcategory, Nonempty (j ⋙ L.obj ≅ F₀)) :
    Extension j P F₀ :=
  ⟨Classical.choose h, Classical.choice (Classical.choose_spec h)⟩

variable {j : K ⥤ C} {P : ObjectProperty (C ⥤ I)} {B : ObjectProperty (C ⥤ Q)}
variable {F₀ : K ⥤ I} (ext : Extension j P F₀)
variable (Ψ : I ⥤ Q) (F : B.FullSubcategory)
variable (onCompacts : F₀ ⋙ Ψ ≅ j ⋙ F.obj)

def restrictedComparison : j ⋙ (ext.functor.obj ⋙ Ψ) ≅ j ⋙ F.obj :=
  (Functor.associator j ext.functor.obj Ψ).symm ≪≫
    isoWhiskerRight ext.restrictIso Ψ ≪≫ onCompacts

/-- Full faithfulness of restriction lifts the specified natural
comparison; not just a family of objectwise isomorphisms. -/
def comparison (compatible : B (ext.functor.obj ⋙ Ψ))
    (ff : (restriction j B).FullyFaithful) :
    (⟨ext.functor.obj ⋙ Ψ, compatible⟩ : B.FullSubcategory) ≅ F :=
  ff.preimageIso (restrictedComparison ext Ψ F onCompacts)

/-- The extended comparison restricts to the specified compact comparison. -/
theorem comparison_restrict (compatible : B (ext.functor.obj ⋙ Ψ))
    (ff : (restriction j B).FullyFaithful) :
    (restriction j B).map (comparison ext Ψ F onCompacts compatible ff).hom =
      (restrictedComparison ext Ψ F onCompacts).hom := by
  exact ff.map_preimage _

/-- Uniqueness of the comparison with the prescribed restriction. -/
theorem comparison_unique (compatible : B (ext.functor.obj ⋙ Ψ))
    (ff : (restriction j B).FullyFaithful)
    (α : (⟨ext.functor.obj ⋙ Ψ, compatible⟩ : B.FullSubcategory) ≅ F)
    (h : (restriction j B).map α.hom = (restrictedComparison ext Ψ F onCompacts).hom) :
    α = comparison ext Ψ F onCompacts compatible ff := by
  apply Iso.ext
  exact ff.map_injective (h.trans (comparison_restrict ext Ψ F onCompacts compatible ff).symm)

/-- Assemble an ambient lift and both comparisons from existence of
an extension, preservation of the selected functor property under
coarsening, and full faithfulness of restriction in the coarse target. -/
noncomputable def assemble {F₀ : K ⥤ I} (Ψ : I ⥤ Q) (F : B.FullSubcategory)
    (onCompacts : F₀ ⋙ Ψ ≅ j ⋙ F.obj)
    (existsExtension : ∃ L : P.FullSubcategory, Nonempty (j ⋙ L.obj ≅ F₀))
    (preserves : ∀ L : P.FullSubcategory, B (L.obj ⋙ Ψ))
    (ff : (restriction j B).FullyFaithful) :
    Σ L : P.FullSubcategory, (j ⋙ L.obj ≅ F₀) × (L.obj ⋙ Ψ ≅ F.obj) :=
  let L := chooseExtension existsExtension
  ⟨L.functor, L.restrictIso, B.ι.mapIso
    (comparison L Ψ F onCompacts (preserves L.functor) ff)⟩

-- Integration test: the compact-stage comparison feeds the extension
-- lemma without needing a global boundedness hypothesis.
example {PI : ObjectProperty I} {PQ : ObjectProperty Q}
    (e : PI.FullSubcategory ≌ PQ.FullSubcategory)
    (square : e.functor ⋙ PQ.ι ≅ PI.ι ⋙ Ψ)
    (hF : ∀ X, PQ ((j ⋙ F.obj).obj X))
    (L : Extension j P (CompactLift.lift e (j ⋙ F.obj) hF))
    (compatible : B (L.functor.obj ⋙ Ψ))
    (ff : (restriction j B).FullyFaithful) :
    L.functor.obj ⋙ Ψ ≅ F.obj :=
  B.ι.mapIso
    (comparison L Ψ F (CompactLift.comparison Ψ e (j ⋙ F.obj) hF square) compatible ff)

end GLC1.CompactExtension
