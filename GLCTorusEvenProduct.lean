import GLCTorusCanonical
import GLCTorusDescent

/-! # Evaluation of the descended product on all classes -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCTorusAW
noncomputable section
universe u
open GLCTorusFrame GLCTorusTotal GLCFoundations
variable (k : Type u) [Field k] {m n p q r s t : ℕ}

variable [CharZero k]

def lifted (x : H k n) : Z k (2*n) := (cycleLift k n).hom x

theorem lifted_class (x : H k n) : cl k (lifted k x) = x :=
  congrArg (fun t => ModuleCat.Hom.hom t x) (cycleLift_π k n)

theorem lifted_read (x : H k n) : readZ k (lifted k x) = (canonical k x).val :=
  congrArg Subtype.val (canonical_lift k x)

def regrade {i j : ℕ} (h : i=j) (x : Coh k i) : Coh k j := h ▸ x

omit [CharZero k] in
theorem regrade_cl {i j : ℕ} (h : i=j) (x : Z k i) (y : Z k j)
    (e : readZ k x = readZ k y) : regrade k h (cl k x) = cl k y := by
  subst j
  rw [read_injective k _ e]
  rfl

def evenProduct (x : H k m) (y : H k n) : H k (m+n) :=
  regrade k (Nat.mul_add 2 m n).symm (cohomologyProduct k x y)

theorem even_formula (x : H k m) (y : H k n) : evenProduct k x y = cup k x y := by
  have h : cohomologyProduct k x y = cl k (cycleProduct k (lifted k x) (lifted k y)) := by
    rw [← product_cl, lifted_class, lifted_class]
  rw [evenProduct, h]
  refine (regrade_cl k _ _ (lifted k (cup k x y)) ?_).trans (lifted_class k _)
  rw [cycleProduct_read, lifted_read, lifted_read, lifted_read, canonical_product]

theorem arbitrary_cocycles (x : Z k (2*m)) (y : Z k (2*n)) :
    regrade k (Nat.mul_add 2 m n).symm (cl k (cycleProduct k x y)) =
      cup k (cl k x) (cl k y) := by
  rw [← product_cl]
  exact even_formula k _ _

end
end GLCTorusAW
