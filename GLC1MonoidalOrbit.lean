import GLC1Orbit
import Mathlib.CategoryTheory.Monoidal.End

/-!
# Ordinary monoidal-action compatibility for the orbit

Mathlib's tensor on endofunctors is F ⋙ G, so a strong monoidal functor
into this category encodes the right-action convention. Nothing here
constructs or compares the geometric left/right actions.
-/

open CategoryTheory CategoryTheory.MonoidalCategory
set_option warningAsError true

universe vS vA uS uA

namespace GLC1

attribute [local instance] CategoryTheory.endofunctorMonoidalCategory

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S]
variable {A : Type uA} [Category.{vA} A]
variable (act : S ⥤ (A ⥤ A)) [act.Monoidal]

/-- Forget an ordinary right action down to the data used by the orbit. -/
def UnitalAction.ofMonoidal : UnitalAction S A where
  act := act
  one := 𝟙_ S
  unitIso := (Functor.Monoidal.εIso act).symm

/-- Tensor compatibility for the orbit, with the right-action composition order. -/
def orbitTensorIso (W : A) (s t : S) :
    ((UnitalAction.ofMonoidal act).orbit W).obj (s ⊗ t) ≅
      (act.obj t).obj (((UnitalAction.ofMonoidal act).orbit W).obj s) :=
  (Functor.Monoidal.μIso act s t).symm.app W

/-- Tensor compatibility is natural in the vacuum. -/
theorem orbitTensorIso_naturality {W W' : A} (g : W ⟶ W') (s t : S) :
    ((UnitalAction.ofMonoidal act).orbitMap g).app (s ⊗ t) ≫
      (orbitTensorIso act W' s t).hom =
    (orbitTensorIso act W s t).hom ≫ (act.obj t).map ((act.obj s).map g) :=
  ((Functor.Monoidal.μIso act s t).inv).naturality g

/-- Tensor compatibility is natural in both spectral arguments. -/
theorem orbitTensorIso_spectral_naturality (W : A) {s s' t t' : S}
    (f : s ⟶ s') (g : t ⟶ t') :
    (act.map (f ⊗ g)).app W ≫ (orbitTensorIso act W s' t').hom =
      (orbitTensorIso act W s t).hom ≫ ((act.map f) ⊗ (act.map g)).app W :=
  (congr_app (Functor.OplaxMonoidal.δ_natural act f g) W).symm

/-- The two ways to compare the orbit at a triple tensor agree. -/
theorem orbitTensorIso_associativity (W : A) (s t u : S) :
    (orbitTensorIso act W (s ⊗ t) u).hom ≫ (act.obj u).map (orbitTensorIso act W s t).hom =
      (act.map (α_ s t u).hom).app W ≫ (orbitTensorIso act W s (t ⊗ u)).hom ≫
        (orbitTensorIso act ((act.obj s).obj W) t u).hom := by
  simpa only [orbitTensorIso, Iso.app_hom, Iso.symm_hom,
    Functor.Monoidal.μIso_inv, NatTrans.comp_app, endofunctorMonoidalCategory_whiskerLeft_app,
    endofunctorMonoidalCategory_whiskerRight_app,
    endofunctorMonoidalCategory_associator_hom_app, Category.comp_id] using
      (congr_app (Functor.OplaxMonoidal.associativity act s t u) W)

/-- The orbit tensor comparison agrees with the spectral left unitor. -/
theorem orbitTensorIso_left_unit (W : A) (s : S) :
    (orbitTensorIso act W (𝟙_ S) s).hom ≫
      (act.obj s).map ((UnitalAction.ofMonoidal act).orbitUnit W).hom =
    (act.map (λ_ s).hom).app W := by
  simpa only [orbitTensorIso, UnitalAction.orbitUnit, UnitalAction.ofMonoidal,
    Iso.app_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv, Functor.Monoidal.εIso_inv,
    NatTrans.comp_app, endofunctorMonoidalCategory_whiskerRight_app,
    endofunctorMonoidalCategory_leftUnitor_hom_app, Category.comp_id] using
      (congr_app (Functor.OplaxMonoidal.left_unitality_hom act s) W)

/-- The orbit tensor comparison agrees with the spectral right unitor. -/
theorem orbitTensorIso_right_unit (W : A) (s : S) :
    (orbitTensorIso act W s (𝟙_ S)).hom ≫
      ((UnitalAction.ofMonoidal act).orbitUnit ((act.obj s).obj W)).hom =
    (act.map (ρ_ s).hom).app W := by
  simpa only [orbitTensorIso, UnitalAction.orbitUnit, UnitalAction.ofMonoidal,
    Iso.app_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv, Functor.Monoidal.εIso_inv,
    NatTrans.comp_app, endofunctorMonoidalCategory_whiskerLeft_app,
    endofunctorMonoidalCategory_rightUnitor_hom_app, Category.comp_id] using
      (congr_app (Functor.OplaxMonoidal.right_unitality_hom act s) W)

/-- A sanity check on composition order: for the regular right action,
the source is W ⊗ (s ⊗ t), and the target is (W ⊗ s) ⊗ t. -/
example (W s t : S) :
    W ⊗ (s ⊗ t) ≅ (W ⊗ s) ⊗ t :=
  orbitTensorIso (tensoringRight S) W s t

end GLC1
