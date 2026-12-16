import GLCLaurentInversion
import GLCProjectiveLineGluing

/-!
# Differential operators on the two charts and their common overlap

Compare the two restrictions in the coordinates of the actual scheme
pullback. Agreement is a condition on the pair of chart operators.
-/

namespace GLCLaurent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open LaurentPolynomial (T invert involutive_invert)
open GLC1.ProjectiveLine.TwoChart
open GLCPolynomialWeyl (differentialEquiv X D)
variable (k : Type u) [Field k]

/-- Intertwining with the actual pullback on sections of D(X). -/
theorem change_pull (F : finiteOrder k)
    (s : Γ(Spec (.of (Polynomial k)), GLC1.ProjectiveLine.Overlap.punctured k)) :
    (change k F).val (GLC1.ProjectiveLine.Overlap.scalars k
        (GLC1.ProjectiveLine.Overlap.pull k s)) =
      invert (F.val (GLC1.ProjectiveLine.Overlap.scalars k s)) := by
  rw [GLC1.ProjectiveLine.Overlap.scalars_pull, change_val, conjugate_apply, involutive_invert]

variable [CharZero k]
local notation "P" => GLCPolynomialWeyl.finiteOrder k

/-- Restrict the infinity chart, expressing its result in the zero chart coordinates. -/
def restrictInfinity : P →ₐ[k] finiteOrder k :=
  (change k).toAlgHom.comp (restrict k)

theorem restrictInfinity_eq (G : P) : restrictInfinity k G = change k (restrict k G) := rfl

theorem change_restrictInfinity (G : P) : change k (restrictInfinity k G) = restrict k G :=
  change_twice k _

theorem restrictInfinity_order_iff (G : P) (n : ℕ) :
    (restrictInfinity k G).val ∈ orderLe k n ↔ G.val ∈ GLCPolynomialWeyl.orderLe k n := by
  rw [restrictInfinity_eq, change_order_iff, restrict_order_iff]

theorem restrictInfinity_injective : Function.Injective (restrictInfinity k) :=
  (change k).injective.comp (restrict_injective k)

theorem restrictInfinity_X :
    (restrictInfinity k (differentialEquiv k (X k))).val = mult k (T (-1)) := by
  rw [restrictInfinity_eq, change_val, restrict_weyl, action_X, conjugate_mult,
    LaurentPolynomial.invert_T]

theorem restrictInfinity_D :
    (restrictInfinity k (differentialEquiv k (D k))).val =
      -(mult k (T 2) * (deriv k).toLinearMap) := by
  rw [restrictInfinity_eq, change_val, restrict_weyl, action_D, conjugate_deriv]

theorem restrictInfinity_D_sq :
    (restrictInfinity k (differentialEquiv k (D k ^ 2))).val =
      term k 2 (T 4) + term k 1 (T 3 + T 3) := by
  rw [restrictInfinity_eq, change_val, restrict_weyl, map_pow, action_D, conjugate_deriv_sq]

/-- An overlap operator extends the zero-chart operator precisely when it
acts on pulled-back polynomials along the first scheme projection. -/
theorem first_extension_iff (H : finiteOrder k) (F : P) :
    H = restrict k F ↔ ∀ p : Polynomial k,
      H.val (coordinates k ((overlapIso k).hom ≫ pullback.fst _ _) p) =
        coordinates k ((overlapIso k).hom ≫ pullback.fst _ _) (F.val p) := by
  simp only [first_polynomial]
  exact ⟨by rintro rfl; exact restrict_apply k F, restrict_unique k F H⟩

/-- The corresponding characterization along the second scheme projection. -/
theorem second_extension_iff (H : finiteOrder k) (G : P) :
    H = restrictInfinity k G ↔ ∀ p : Polynomial k,
      H.val (coordinates k ((overlapIso k).hom ≫ pullback.snd _ _) p) =
        coordinates k ((overlapIso k).hom ≫ pullback.snd _ _) (G.val p) := by
  simp only [second_polynomial]
  constructor
  · rintro rfl p
    rw [restrictInfinity_eq, change_val, conjugate_apply, involutive_invert, restrict_apply]
  · intro h
    apply (change k).injective
    rw [change_restrictInfinity]
    apply restrict_unique
    intro p
    rw [change_val, conjugate_apply, h, involutive_invert]

/-- A pair matches exactly when there is a unique finite-order operator
intertwining both actual pullbacks. -/
theorem overlap_iff (F G : P) :
    restrict k F = restrictInfinity k G ↔
      ∃! H : finiteOrder k,
        (∀ p : Polynomial k,
          H.val (coordinates k ((overlapIso k).hom ≫ pullback.fst _ _) p) =
            coordinates k ((overlapIso k).hom ≫ pullback.fst _ _) (F.val p)) ∧
        (∀ p : Polynomial k,
          H.val (coordinates k ((overlapIso k).hom ≫ pullback.snd _ _) p) =
            coordinates k ((overlapIso k).hom ≫ pullback.snd _ _) (G.val p)) := by
  constructor
  · intro h
    exact ⟨restrict k F, ⟨(first_extension_iff k _ _).mp rfl,
      (second_extension_iff k _ _).mp h⟩, fun H hH => (first_extension_iff k H F).mpr hH.1⟩
  · rintro ⟨H,⟨hF,hG⟩,_⟩
    exact ((first_extension_iff k H F).mpr hF).symm.trans ((second_extension_iff k H G).mpr hG)

/-- A second-order pair matching on the intersection, with its first-order term. -/
theorem overlap_D_sq :
    restrict k (differentialEquiv k
      (X k ^ 4 * D k ^ 2 + (X k ^ 3 + X k ^ 3) * D k)) =
    restrictInfinity k (differentialEquiv k (D k ^ 2)) := by
  apply Subtype.ext
  rw [restrictInfinity_D_sq, restrict_weyl]
  simp only [map_add, map_mul, map_pow, action_X, action_D, term, pow_one]
  rw [← map_pow, ← map_pow, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow]
  rfl

end
end GLCLaurent
