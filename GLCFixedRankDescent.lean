import GLCAmitsurModuleCategory
import GLCInvariantRank
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Faithfully flat descent in fixed rank

The two full subcategories impose finite projectivity and rank n at
every prime. The maps in the cover category still include every
coaction-preserving linear map. The unit and counit are the module
round trips restricted to these objects.
-/

open CategoryTheory TensorProduct
open GLCAmitsurModuleCategory (Coact)
open GLCFiniteDescent

namespace GLCFixedRankDescent
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] (n : ℕ)

/-- Finite projective modules of constant stalk rank n over A. -/
def baseRank : ObjectProperty (ModuleCat.{v} A) := fun M =>
  Module.Finite A M ∧ Module.Projective A M ∧
    ∀ p : PrimeSpectrum A, Module.rankAtStalk M p = n

/-- The corresponding condition on the underlying B-module of a coaction. -/
def coverRank : ObjectProperty (Coact A B) := fun P =>
  Module.Finite B P.carrier ∧ Module.Projective B P.carrier ∧
    ∀ q : PrimeSpectrum B, Module.rankAtStalk P.carrier q = n

abbrev Base := (baseRank.{u, v} A n).FullSubcategory
abbrev Cover := (coverRank A B n).FullSubcategory

/-- Extending scalars preserves the specified rank over every prime of B. -/
theorem extend_rank (X : Base.{u, v} A n) :
    coverRank A B n ((GLCAmitsurModuleCategory.extend A B).obj X.obj) := by
  obtain ⟨hf, hp, hr⟩ := X.property
  change Module.Finite B (B ⊗[A] X.obj) ∧ Module.Projective B (B ⊗[A] X.obj) ∧
    ∀ q : PrimeSpectrum B, Module.rankAtStalk (B ⊗[A] X.obj) q = n
  refine ⟨inferInstance, inferInstance, fun q => ?_⟩
  rw [rankAtStalk_eq_fiber, ← fiber_finrank_eq A B (LinearEquiv.refl B (B ⊗[A] X.obj)) q,
    ← rankAtStalk_eq_fiber]
  exact hr _

/-- Scalar extension on the full subcategories, before requiring faithful flatness. -/
def extend : Base.{u, v} A n ⥤ Cover A B n :=
  (coverRank A B n).lift ((baseRank A n).ι ⋙ GLCAmitsurModuleCategory.extend A B)
    (extend_rank A B n)

variable [Module.FaithfullyFlat A B]

/-- Descent of finite projectivity and of the rank are both used here. -/
theorem fixed_rank (P : Cover A B n) :
    baseRank A n ((GLCAmitsurModuleCategory.fixed A B).obj P.obj) := by
  obtain ⟨hf, hp, hr⟩ := P.property
  obtain ⟨hi, hj⟩ := finite_projective_invariants A B P.obj.carrier P.obj.datum hf hp
  exact ⟨hi, hj, (constant_rank_invariants_iff A B P.obj.carrier P.obj.datum hf hp n).mpr hr⟩

/-- Restrict compatible morphisms to the actual invariant submodules. -/
def fixed : Cover A B n ⥤ Base.{u, v} A n :=
  (baseRank A n).lift ((coverRank A B n).ι ⋙ GLCAmitsurModuleCategory.fixed A B)
    (fixed_rank A B n)

/-- The unit and counit are induced by the original maps in the ambient categories. -/
def equivalence : Base.{u, v} A n ≌ Cover A B n where
  functor := extend A B n
  inverse := fixed A B n
  unitIso := NatIso.ofComponents
    (fun X => (baseRank A n).isoMk ((GLCAmitsurModuleCategory.unitIso A B).app X.obj))
    (fun f => (GLCAmitsurModuleCategory.unitIso A B).hom.naturality
      ((baseRank A n).ι.map f))
  counitIso := NatIso.ofComponents
    (fun P => (coverRank A B n).isoMk ((GLCAmitsurModuleCategory.counitIso A B).app P.obj))
    (fun f => (GLCAmitsurModuleCategory.counitIso A B).hom.naturality
      ((coverRank A B n).ι.map f))
  functor_unitIso_comp X := (GLCAmitsurModuleCategory.equivalence A B).functor_unitIso_comp X.obj

/-- All A-linear maps correspond to all compatible B-linear maps between extensions. -/
def compatibleHomEquiv (X Y : Base.{u, v} A n) :
    (X.obj →ₗ[A] Y.obj) ≃ GLCAmitsurModuleCategory.Hom
      ((extend A B n).obj X).obj ((extend A B n).obj Y).obj :=
  ModuleCat.homEquiv.symm.trans ((equivalence A B n).fullyFaithfulFunctor.homEquiv
    (X := X) (Y := Y))

theorem compatibleHomEquiv_apply (X Y : Base.{u, v} A n) (f : X.obj →ₗ[A] Y.obj) :
    (compatibleHomEquiv A B n X Y f).hom = AlgebraTensorModule.lTensor B B f := rfl

/-- To descend a compatible arrow between extensions, restrict it to
invariants and conjugate by the two canonical unit comparisons. -/
theorem compatibleHomEquiv_symm_apply (X Y : Base.{u, v} A n)
    (g : GLCAmitsurModuleCategory.Hom ((extend A B n).obj X).obj ((extend A B n).obj Y).obj)
    (x : X.obj) :
    (compatibleHomEquiv A B n X Y).symm g x =
      (GLCAmitsurRoundTrip.baseEquiv A B Y.obj).symm
        (GLCAmitsurRoundTrip.mapInvariants A B g.hom g.comm
          (GLCAmitsurRoundTrip.baseEquiv A B X.obj x)) := rfl

/-- On arbitrary compatible arrows the inverse functor is restriction. -/
theorem inverse_map {P Q : Cover A B n} (f : P ⟶ Q) :
    ((baseRank A n).ι.map ((equivalence A B n).inverse.map f)).hom =
      GLCAmitsurRoundTrip.mapInvariants A B ((coverRank A B n).ι.map f).hom
        ((coverRank A B n).ι.map f).comm := rfl

theorem unit_hom (X : Base.{u, v} A n) :
    ((baseRank A n).ι.map ((equivalence A B n).unitIso.hom.app X)).hom =
      (GLCAmitsurRoundTrip.baseEquiv A B X.obj).toLinearMap := rfl

theorem counit_hom (P : Cover A B n) :
    ((coverRank A B n).ι.map ((equivalence A B n).counitIso.hom.app P)).hom =
      (GLCAmitsurEffective.recover A B P.obj.carrier P.obj.datum).toLinearMap := rfl

end
end GLCFixedRankDescent
