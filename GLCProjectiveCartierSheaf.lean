import GLCProjectiveCartierPush
import GLCAffineTildeHomEquiv
import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-! Sheafify the split maps of modules over the downstairs affine ring.
The degree-one assertion is a cokernel against arbitrary module sheaves. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ModuleCat
open GLCAffineTildeFunctor GLCAffineTildeHomEquiv
namespace GLC1.ProjectiveLine.Cartier
noncomputable section
universe u
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {R : Type u} [CommRing R]
local notation "F" => tildeFunctor R

private theorem additive (R : Type u) [CommRing R] : (tildeFunctor R).Additive where
  map_add {X Y f g} := by
    let T := tildeFunctor R
    apply (homEquiv X (tilde Y)).injective
    have e (a : X ⟶ Y) : homEquiv X (tilde Y) (T.map a) = a ≫ homEquiv Y (tilde Y) (𝟙 _) := by
      simpa only [Category.comp_id] using homEquiv_naturality_source a (𝟙 (tilde Y))
    rw [e, Preadditive.add_comp, ← e, ← e]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

attribute [local instance] additive

variable {V B : Type u} [AddCommGroup V] [Module R V] [AddCommGroup B] [Module R B]

def associated (f : V →ₗ[R] B) : tilde (ModuleCat.of R V) ⟶ tilde (ModuleCat.of R B) :=
  (F).map (ModuleCat.ofHom (X := ModuleCat.of R V) (Y := ModuleCat.of R B) f)

variable {d : V →ₗ[R] V} (s : Split d B)

theorem associated_kills : associated d ≫ associated s.c₁ = 0 := by
  unfold associated
  rw [← Functor.map_comp]
  exact (congrArg (F).map (ModuleCat.hom_ext (LinearMap.ext s.kills) :
    (ModuleCat.ofHom (X := ModuleCat.of R V) (Y := ModuleCat.of R V) d ≫
      ModuleCat.ofHom (Y := ModuleCat.of R B) s.c₁) = 0)).trans ((F).map_zero _ _)

theorem associated_closed : associated s.i₀ ≫ associated d = 0 := by
  unfold associated
  rw [← Functor.map_comp]
  exact (congrArg (F).map (ModuleCat.hom_ext (LinearMap.ext s.closed) :
    (ModuleCat.ofHom (X := ModuleCat.of R B) (Y := ModuleCat.of R V) s.i₀ ≫
      ModuleCat.ofHom (Y := ModuleCat.of R V) d) = 0)).trans ((F).map_zero _ _)

private theorem associated_left (i : B →ₗ[R] V) (c : V →ₗ[R] B) (h : ∀ x, c (i x) = x) :
    associated i ≫ associated c = 𝟙 _ := by
  unfold associated
  rw [← Functor.map_comp]
  exact (congrArg (F).map (ModuleCat.hom_ext (LinearMap.ext h) :
    (ModuleCat.ofHom (X := ModuleCat.of R B) (Y := ModuleCat.of R V) i ≫
      ModuleCat.ofHom (Y := ModuleCat.of R B) c) = 𝟙 _)).trans ((F).map_id _)

private theorem associated_sum (i : B →ₗ[R] V) (c : V →ₗ[R] B) (a b : V →ₗ[R] V)
    (h : ∀ x, i (c x) + b (a x) = x) :
    associated c ≫ associated i + associated a ≫ associated b = 𝟙 _ := by
  unfold associated
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add]
  exact (congrArg (F).map (ModuleCat.hom_ext (LinearMap.ext h) :
    (ModuleCat.ofHom (X := ModuleCat.of R V) (Y := ModuleCat.of R B) c ≫
      ModuleCat.ofHom (Y := ModuleCat.of R V) i) +
    (ModuleCat.ofHom (X := ModuleCat.of R V) (Y := ModuleCat.of R V) a ≫
      ModuleCat.ofHom (Y := ModuleCat.of R V) b) = 𝟙 _)).trans ((F).map_id _)

def associatedCokernel : IsColimit (CokernelCofork.ofπ _ (associated_kills s)) :=
  CokernelCofork.IsColimit.ofπ _ _ (fun f _ => associated s.i₁ ≫ f)
    (fun f hf => by
      have h := congrArg (fun t => t ≫ f) (associated_sum _ _ _ _ s.hom₁)
      simpa only [Preadditive.add_comp, Category.assoc, hf, comp_zero, add_zero, Category.id_comp]
        using h)
    (fun f _ g hg => by
      dsimp only
      rw [← hg, ← Category.assoc, associated_left _ _ s.left₁, Category.id_comp])

def associatedKernel : IsLimit (KernelFork.ofι _ (associated_closed s)) :=
  KernelFork.IsLimit.ofι _ _ (fun f _ => f ≫ associated s.c₀)
    (fun f hf => by
      have h := congrArg (fun t => f ≫ t) (associated_sum _ _ _ _ s.hom₀)
      simpa only [Preadditive.comp_add, ← Category.assoc, hf, zero_comp, add_zero, Category.comp_id]
        using h)
    (fun f _ g hg => by
      dsimp only
      rw [← hg, Category.assoc, associated_left _ _ s.left₀, Category.comp_id])

open Polynomial TwoChart
variable (k : Type u) [Field k] (p : ℕ) [NeZero p] [CharP k p]

/-- Actual kernel and cokernel cones for the associated sheaves of the
restricted modules. The direct-image comparison is separate. -/
def chartKernel (i : Side.{u}) := associatedKernel (affinePush k i p)
def chartCokernel (i : Side.{u}) := associatedCokernel (affinePush k i p)
def overlapKernel := associatedKernel (laurentPush k p)
def overlapCokernel := associatedCokernel (laurentPush k p)

end
end GLC1.ProjectiveLine.Cartier
