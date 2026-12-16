import GLCAffineCartierEquivalence
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Restriction of affine Cartier to the punctured line

Use the full subcategories of modules for which the identity is already
a localization. The p Taylor coordinates turn X^p into p copies of Y.
-/

open CategoryTheory Polynomial GLCAffineTaylor
namespace GLCAffineCartier.Punctured
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

variable (k : Type u) [Field k] (p : ℕ)

/-- Downstairs, X in Lean denotes the variable Y. -/
def downstairs : ObjectProperty (ModuleCat.{u} k[X]) := fun M =>
  IsLocalizedModule (Submonoid.powers (X : k[X])) (LinearMap.id : M →ₗ[k[X]] M)

/-- Upstairs, keep the operator and all horizontal morphisms. -/
def upstairs : ObjectProperty (Differential k p) := fun P =>
  IsLocalizedModule (Submonoid.powers (X : k[X]))
    (LinearMap.id : P.carrier →ₗ[k[X]] P.carrier)

theorem localized_iff (M : Type u) [AddCommGroup M] [Module k[X] M] {n : ℕ} (hn : n ≠ 0) :
    IsLocalizedModule (Submonoid.powers (X : k[X])) (LinearMap.id : M →ₗ[k[X]] M) ↔
      Function.Bijective (fun x : M => (X : k[X]) ^ n • x) := by
  change _ ↔ Function.Bijective (algebraMap k[X] (Module.End k[X] M) (X ^ n))
  rw [← Module.End.isUnit_iff, map_pow, isUnit_pow_iff hn]
  constructor
  · intro h
    exact h.map_units ⟨X, 1, pow_one _⟩
  · intro h
    refine ⟨?_, fun m => ⟨(m, 1), one_smul _ _⟩, fun e => ⟨1, congrArg _ e⟩⟩
    rintro ⟨_, i, rfl⟩
    simpa only [map_pow] using h.pow i

private theorem conjugate {A B : Type u} {f : A → B} (hf : Function.Bijective f)
    {a : A → A} {b : B → B} (h : ∀ x, f (a x) = b (f x)) :
    Function.Bijective a ↔ Function.Bijective b := by
  have e : f ∘ a = b ∘ f := funext h
  let g := Equiv.ofBijective f hf
  rw [← EquivLike.comp_bijective a g, ← EquivLike.bijective_comp g b]
  exact (congrArg Function.Bijective e).to_iff

private theorem pi_iff {A : Type u} [NeZero p] (a : A → A) :
    Function.Bijective a ↔ Function.Bijective (fun v : Fin p → A => fun i => a (v i)) := by
  constructor
  · intro ha
    exact Function.Bijective.piMap (f := fun _ : Fin p => a) (fun _ => ha)
  · intro h
    constructor
    · intro x y hxy
      exact congrFun (h.1 (a₁ := fun _ => x) (a₂ := fun _ => y) (funext fun _ => hxy)) 0
    · intro y
      obtain ⟨v, hv⟩ := h.2 (fun _ => y)
      exact ⟨v 0, congrFun hv 0⟩

variable [CharP k p] [NeZero p]
local notation "E₀" => equivalence k p

theorem downstairs_iff (M : ModuleCat.{u} k[X]) :
    downstairs k M ↔ Function.Bijective (fun x : M => (X : k[X]) • x) := by
  simpa only [pow_one] using localized_iff k M one_ne_zero

/-- Multiplication by X^p on the Taylor decomposition acts by Y in each coordinate. -/
theorem local_iff (P : Differential k p) :
    downstairs k ((E₀).inverse.obj P) ↔ upstairs k p P := by
  rw [downstairs_iff, upstairs, localized_iff k P.carrier (NeZero.ne p)]
  let a := fun x : (E₀).inverse.obj P => (X : k[X]) • x
  let e := decomposition p P.conn P.nil
  rw [pi_iff p a]
  apply conjugate e.bijective
  intro v
  rw [← coordinates_X k p]
  exact e.map_smul (coordinates k p X) v

theorem extend_local (M : ModuleCat.{u} k[X]) (h : downstairs k M) :
    upstairs k p ((E₀).functor.obj M) := by
  rw [← local_iff, downstairs_iff]
  exact (conjugate (ConcreteCategory.bijective_of_isIso ((E₀).unit.app M))
    (a := fun x : M => (X : k[X]) • x) (fun x => map_smul ((E₀).unit.app M).hom X x)).mp
    ((downstairs_iff k M).mp h)

private def restrictEquivalence {C D : Type*} [Category C] [Category D]
    (e : C ≌ D) (P : ObjectProperty C) (Q : ObjectProperty D)
    (f : ∀ X, P X → Q (e.functor.obj X)) (g : ∀ Y, Q Y → P (e.inverse.obj Y)) :
    P.FullSubcategory ≌ Q.FullSubcategory where
  functor := Q.lift (P.ι ⋙ e.functor) (fun X => f X.obj X.property)
  inverse := P.lift (Q.ι ⋙ e.inverse) (fun Y => g Y.obj Y.property)
  unitIso := NatIso.ofComponents (fun X => P.isoMk (e.unitIso.app X.obj))
    (fun a => e.unit.naturality a)
  counitIso := NatIso.ofComponents (fun Y => Q.isoMk (e.counitIso.app Y.obj))
    (fun a => e.counit.naturality a)
  functor_unitIso_comp X := e.functor_unit_comp X.obj

/-- The affine equivalence on modules already localized at Y and X, respectively. -/
def onOpen : (downstairs k).FullSubcategory ≌ (upstairs k p).FullSubcategory :=
  restrictEquivalence (E₀) _ _ (extend_local k p) (fun P => (local_iff k p P).mpr)

theorem unit_restrict (M : (downstairs k).FullSubcategory) :
    (downstairs k).ι.map ((onOpen k p).unit.app M) = (E₀).unit.app M.obj := rfl

theorem counit_restrict (P : (upstairs k p).FullSubcategory) :
    (upstairs k p).ι.map ((onOpen k p).counit.app P) = (E₀).counit.app P.obj := rfl

end
end GLCAffineCartier.Punctured
