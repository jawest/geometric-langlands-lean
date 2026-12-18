import GLCSpectralGammaCanonical
import GLCSpectralGammaLaws

/-! # Functoriality of the intrinsic fiber and naturality of its idempotence map -/

open CategoryTheory
open scoped Polynomial TensorProduct
open LaurentPolynomial
namespace GLCSpectral.Koszul.Telescope
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {i : ℤ}

variable {C : Data k V} {B : Data k W} (f : Morph C B)

def invertMap : Morph (invert C) (invert B) := by
  letI := ambient C
  letI := tower C
  letI := ambient B
  letI := tower B
  exact localMap C (fun _ _ => rfl) B (fun _ _ => rfl) f

theorem eta_natural (x : V) : (invertMap f).f ((eta C).f x) = (eta B).f (f.f x) := by
  letI := ambient C
  letI := tower C
  letI := ambient B
  letI := tower B
  exact unit_natural C (fun _ _ => rfl) B (fun _ _ => rfl) f x

def supportMap : Morph (supportFiber C) (supportFiber B) :=
  mapFiber (eta C) (eta B) f (invertMap f) (eta_natural f)

theorem support_natural :
    thenMap (enterFiber (eta C)) (supportMap f) =
      thenMap (downMap (invertMap f)) (enterFiber (eta B)) ∧
    thenMap (supportMap f) (counit B) = thenMap (counit C) f ∧
    thenMap f (eta B) = thenMap (eta C) (invertMap f) :=
  ⟨enter_natural _ _ _ _ _,forget_natural _ _ _ _ _,morph_ext (fun x => (eta_natural f x).symm)⟩

theorem collapse_natural :
    thenMap (supportMap (supportMap f)) (counit (supportFiber B)) =
    thenMap (counit (supportFiber C)) (supportMap f) := (support_natural (supportMap f)).2.1

theorem support_id (C : Data k V) : supportMap (ident C) = ident (supportFiber C) := by
  letI := ambient C
  letI := tower C
  exact gamma_id C (fun _ _ => rfl)

variable {U : Type u} [AddCommGroup U] [Module k U] {A : Data k U} (g : Morph B A)

theorem support_comp :
    supportMap (thenMap f g) = thenMap (supportMap f) (supportMap g) := by
  letI := ambient C
  letI := tower C
  letI := ambient B
  letI := tower B
  letI := ambient A
  letI := tower A
  exact gamma_comp C (fun _ _ => rfl) B (fun _ _ => rfl) f A (fun _ _ => rfl) g

end
end GLCSpectral.Koszul.Telescope
