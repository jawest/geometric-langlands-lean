import GLC1MonoidalOrbit
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# Ordinary left actions

Mathlib composes endofunctors in diagrammatic order. Reversing the tensor
order of the source (but not its arrows) models a genuine left action,
without requiring a braiding.
-/

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalOpposite
set_option warningAsError true

universe vS vA uS uA

namespace GLC1

attribute [local instance] CategoryTheory.endofunctorMonoidalCategory

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S]
variable {A : Type uA} [Category.{vA} A]
variable (act : Sᴹᵒᵖ ⥤ (A ⥤ A)) [act.Monoidal]

/-- Forget the reversed tensor comparison and retain the action and its
unitor on the original underlying category. -/
def leftUnitalAction : UnitalAction S A where
  act := mopFunctor S ⋙ act
  one := 𝟙_ S
  unitIso := (UnitalAction.ofMonoidal act).unitIso

/-- Precompose the ordinary orbit with the underlying functor to the
monoidal opposite. The source arrows are unchanged. -/
def leftOrbit (W : A) : S ⥤ A :=
  mopFunctor S ⋙ (UnitalAction.ofMonoidal act).orbit W

/-- The value of the left orbit at the tensor unit is the vacuum. -/
def leftOrbitUnit (W : A) : (leftOrbit act W).obj (𝟙_ S) ≅ W :=
  (UnitalAction.ofMonoidal act).orbitUnit W

/-- Acting by s ⊗ t in a left action means acting by t first, then s. -/
def leftOrbitTensorIso (W : A) (s t : S) :
    (leftOrbit act W).obj (s ⊗ t) ≅ (act.obj (mop s)).obj ((leftOrbit act W).obj t) :=
  orbitTensorIso act W (mop t) (mop s)

/-- The tensor comparison is natural in the two spectral arguments. -/
theorem leftOrbitTensorIso_spectral_naturality (W : A) {s s' t t' : S}
    (f : s ⟶ s') (g : t ⟶ t') :
    (leftOrbit act W).map (f ⊗ g) ≫ (leftOrbitTensorIso act W s' t').hom =
      (leftOrbitTensorIso act W s t).hom ≫
        ((act.map g.mop) ⊗ (act.map f.mop)).app W :=
  orbitTensorIso_spectral_naturality act W g.mop f.mop

/-- Associativity reuses the right-action law with the tensor arguments
reversed. The associator in the monoidal opposite is the inverse one. -/
theorem leftOrbitTensorIso_associativity (W : A) (s t u : S) :
    (leftOrbitTensorIso act W s (t ⊗ u)).hom ≫
        (act.obj (mop s)).map (leftOrbitTensorIso act W t u).hom =
      (leftOrbit act W).map (α_ s t u).inv ≫ (leftOrbitTensorIso act W (s ⊗ t) u).hom ≫
        (leftOrbitTensorIso act ((leftOrbit act W).obj u) s t).hom :=
  orbitTensorIso_associativity act W (mop u) (mop t) (mop s)

/-- The unit comparison at the outer action gives the left unitor. -/
theorem leftOrbitTensorIso_left_unit (W : A) (s : S) :
    (leftOrbitTensorIso act W (𝟙_ S) s).hom ≫
      (leftOrbitUnit act ((leftOrbit act W).obj s)).hom =
    (leftOrbit act W).map (λ_ s).hom :=
  orbitTensorIso_right_unit act W (mop s)

/-- The unit comparison at the inner action gives the right unitor. -/
theorem leftOrbitTensorIso_right_unit (W : A) (s : S) :
    (leftOrbitTensorIso act W s (𝟙_ S)).hom ≫
      (act.obj (mop s)).map (leftOrbitUnit act W).hom =
    (leftOrbit act W).map (ρ_ s).hom :=
  orbitTensorIso_left_unit act W (mop s)

section Normalization

variable {B : Type uA} [Category.{vS} B]
variable (leftAct : Sᴹᵒᵖ ⥤ (B ⥤ B)) [leftAct.Monoidal]

/-- The coarse right adjoint of the left orbit satisfies ordinary
Whittaker normalization, conditional on the same representability input. -/
def leftCoarseNormalization (W : B) {R : B → S}
    (e : ∀ s M, ((leftOrbit leftAct W).obj s ⟶ M) ≃ (s ⟶ R M))
    (natural : ∀ (s t : S) (M : B) (f : s ⟶ t) (g : (leftOrbit leftAct W).obj t ⟶ M),
      e s M ((leftOrbit leftAct W).map f ≫ g) = f ≫ e t M g) :
    coarse e natural ⋙ coyoneda.obj (Opposite.op (𝟙_ S)) ≅
      coyoneda.obj (Opposite.op W) :=
  (leftUnitalAction leftAct).coarseNormalization W e natural

end Normalization

/-- Order-sensitive test on the regular action. No symmetry of S is assumed. -/
example (W s t : S) :
    mop ((s ⊗ t) ⊗ W) ≅ mop (s ⊗ (t ⊗ W)) :=
  leftOrbitTensorIso (tensoringRight Sᴹᵒᵖ) (mop W) s t

end GLC1
