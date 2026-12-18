import GLCSpencerDgLifts

/-! The ordered cup of matrix-valued functions and one-forms. Composition uses Mathlib's actual Hom complex, including the vanishing degree-two component. -/

namespace GLCSpencer.LocalDg
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 110000

open CochainComplex.HomComplex GLC1.ProjectiveLine MatCup
abbrev Local (S : Type u) := Mat S × Mat S

variable {k R S : Type u} [Field k] [Ring R] [Algebra k R] [CommRing S] [Algebra k S]

def cup (x y : Local S) : Local S := (x.1 * y.1, x.1 * y.2 + x.2 * y.1)
def deRham (d : S → S) (x : Local S) : Local S := (0, x.1.map d)

abbrev Nonneg (k : Type u) [Field k] {R : Type u} [Ring R] [Algebra k R] (D : R) :=
  End k D 0 × End k D 1

variable (μ : S →ₐ[k] R) (D : R)

def lift (x : Local S) : Nonneg k D := (lift0 μ D x.1, lift1 μ D x.2)

def compose (x y : Nonneg k D) : Nonneg k D :=
  (y.1.comp x.1 rfl, y.2.comp x.1 (add_zero (1 : ℤ)) + y.1.comp x.2 (zero_add (1 : ℤ)))

def boundary (x : Nonneg k D) : Nonneg k D := (0, δ 0 1 x.1)

theorem composition (x y : Local S) :
    compose D (lift μ D x) (lift μ D y) = lift μ D (cup x y) := by
  refine Prod.ext (product00 μ D _ _) ?_
  change (lift1 μ D y.2).comp (lift0 μ D x.1) (show (1:ℤ)+0=1 from rfl) +
      (lift0 μ D y.1).comp (lift1 μ D x.2) (show (0:ℤ)+1=1 from rfl) = _
  rw [product01,product10,← lift1_add]
  rfl

theorem lift0_zero : lift0 μ D 0 = 0 := by
  have e := lift0_add μ D 0 0
  rw [zero_add] at e
  exact add_left_cancel ((add_zero _).trans e).symm

theorem chain (d : S → S) (h : ∀ p, μ p * D - D * μ p = -μ (d p)) (x : Local S) :
    boundary D (lift μ D x) = lift μ D (deRham d x) :=
  Prod.ext (lift0_zero μ D).symm (lift_d μ D d h x.1)

end
end GLCSpencer.LocalDg
