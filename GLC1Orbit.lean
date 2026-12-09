import GLC1Coarse

/-!
# GLC I §1.4.1–1.4.6: orbit functor and normalization

This file uses the ordinary unital part of an action. It does not construct
the geometric spectral action, or formalize its tensor or higher coherence.
-/

open CategoryTheory
set_option warningAsError true

universe vS vA uS uA

namespace GLC1

/-- The part of an ordinary action used by the orbit calculation.
A full monoidal action must also provide the tensor comparison and coherences. -/
structure UnitalAction (S : Type uS) (A : Type uA)
    [Category.{vS} S] [Category.{vA} A] where
  act : S ⥤ (A ⥤ A)
  one : S
  unitIso : act.obj one ≅ 𝟭 A

namespace UnitalAction

variable {S : Type uS} [Category.{vS} S]
variable {A : Type uA} [Category.{vA} A]
variable (ρ : UnitalAction S A)

/-- Evaluate the action at the vacuum W. -/
def orbit (W : A) : S ⥤ A where
  obj s := (ρ.act.obj s).obj W
  map f := (ρ.act.map f).app W
  map_id s := by rw [ρ.act.map_id]; rfl
  map_comp f g := by rw [ρ.act.map_comp]; rfl

/-- Evaluating the action's unitor at the vacuum gives the orbit-unit isomorphism. -/
def orbitUnit (W : A) : (ρ.orbit W).obj ρ.one ≅ W :=
  ρ.unitIso.app W

/-- A morphism of vacua induces a natural transformation of orbit functors. -/
def orbitMap {W W' : A} (g : W ⟶ W') : ρ.orbit W ⟶ ρ.orbit W' where
  app s := (ρ.act.obj s).map g
  naturality _ _ f := ((ρ.act.map f).naturality g).symm

/-- The orbit functor varies functorially with the vacuum. -/
def orbitFamily : A ⥤ (S ⥤ A) where
  obj := ρ.orbit
  map := ρ.orbitMap
  map_id W := by
    ext s
    exact (ρ.act.obj s).map_id W
  map_comp f g := by
    ext s
    exact (ρ.act.obj s).map_comp f g

/-- The orbit-unit isomorphism is natural in the vacuum. -/
theorem orbitUnit_naturality {W W' : A} (g : W ⟶ W') :
    (ρ.orbitMap g).app ρ.one ≫ (ρ.orbitUnit W').hom =
      (ρ.orbitUnit W).hom ≫ g :=
  ρ.unitIso.hom.naturality g

section Normalization

variable {B : Type uA} [Category.{vS} B] (σ : UnitalAction S B)

/-- The composed ordinary statement: given objectwise representability of
the orbit, the coarse right adjoint satisfies the vacuum normalization.
The identification at the unit is derived from the action, not assumed again. -/
def coarseNormalization (W : B) {R : B → S}
    (e : ∀ s M, ((σ.orbit W).obj s ⟶ M) ≃ (s ⟶ R M))
    (natural : ∀ (s t : S) (M : B) (f : s ⟶ t)
        (g : (σ.orbit W).obj t ⟶ M),
      e s M ((σ.orbit W).map f ≫ g) = f ≫ e t M g) :
    coarse e natural ⋙ coyoneda.obj (Opposite.op σ.one) ≅
      coyoneda.obj (Opposite.op W) :=
  whittakerNormalization (coarseAdjunction e natural) σ.one (σ.orbitUnit W)

end Normalization

end UnitalAction
end GLC1
