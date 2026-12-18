import GLCSpencerDgProduct
import GLCSpencerTwoClass

/-! Specialization to actual finite-order operators and a left inverse by evaluation on the free generators. -/

namespace GLCSpencer.LocalDg
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 110000

section
open GLC1.ProjectiveLine MatCup
variable {k R S : Type u} [Field k] [Ring R] [Algebra k R] [CommRing S] [Algebra k S]
  (μ : S →ₐ[k] R) (D : R)

def value (f : Two.Hom k R R) (i j : Fin 2) := Two.entries k R R f i j 1

theorem value_matrix (a : Mat S) (i j : Fin 2) :
    value (matrix μ a) i j = μ (a i j) := by
  rw [value,matrix_entry]
  exact one_mul _

def read (ev : R → S) (z : Nonneg k D) : Local S :=
  (Matrix.of fun i j => ev (value (z.1.v 2 2 rfl).hom i j),
   Matrix.of fun i j => ev (value (-(z.2.v 1 2 rfl).hom) i j))

theorem read_lift (ev : R → S) (h : ∀ p, ev (μ p) = p) (x : Local S) :
    read D ev (lift μ D x) = x := by
  apply Prod.ext <;> apply Matrix.ext <;> intro i j
  · change ev (value (matrix μ x.1) i j) = _
    rw [value_matrix,h]
  · change ev (value (- - matrix μ x.2) i j) = _
    rw [neg_neg (matrix μ x.2),value_matrix,h]
end

open GLC1.ProjectiveLine MatCup TwoChart Cech
open GLCLaurent LaurentPolynomial
variable (k : Type u) [Field k]
local notation "P" => Polynomial k
local notation "L" => LaurentPolynomial k
local notation "A" => GLCPolynomialWeyl.finiteOrder k
local notation "B" => GLCLaurent.finiteOrder k

abbrev poly (x : Local (P)) := lift (mulP k) (dP k) x
abbrev laurent (x : Local (L)) := lift (mulL k) (dL k) x

theorem chainP (x : Local (P)) :
    boundary (dP k) (poly k x) = poly k (deRham Polynomial.derivative x) := by
  apply chain
  intro p
  have e : dP k * mulP k p - mulP k p * dP k = mulP k (Polynomial.derivative p) :=
    Subtype.ext (GLCPolynomialWeyl.comm_D k p)
  rw [← e]
  exact (neg_sub (dP k * mulP k p) (mulP k p * dP k)).symm

theorem chainL (x : Local (L)) :
    boundary (dL k) (laurent k x) = laurent k (deRham (deriv k) x) := by
  apply chain
  intro p
  have e : dL k * mulL k p - mulL k p * dL k = mulL k (deriv k p) :=
    Subtype.ext (comm_deriv k p)
  rw [← e]
  exact (neg_sub (dL k * mulL k p) (mulL k p * dL k)).symm

theorem readP (x : Local (P)) : read (dP k) (evalP k) (poly k x) = x :=
  read_lift _ _ _ (eval_mulP k) x

theorem readL (x : Local (L)) : read (dL k) (evalL k) (laurent k x) = x :=
  read_lift _ _ _ (eval_mulL k) x

end
end GLCSpencer.LocalDg
