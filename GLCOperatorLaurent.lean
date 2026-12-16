import GLCOperatorOverlap

/-!
# Identifying the sheaf transition in Laurent coordinates

Each chart uses its own variable as the positive Laurent generator.
In these two coordinates the map on the entire intersection is the
previously computed conjugation, including the lower-order correction.
-/

open CategoryTheory Opposite AlgebraicGeometry GLCPrincipal
open GLC1.ProjectiveLine GLC1.ProjectiveLine.TwoChart GLC1.ProjectiveLine.Twist
open LaurentPolynomial (invert T involutive_invert)
namespace GLCOperatorSheaf
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 550000

variable (k : Type u) [Field k]
local notation "L" => LaurentPolynomial k
local notation "p₀" => projection k Side.zero
local notation "p₁" => projection k Side.infinity

theorem chartRing_top {W : Scheme.{u}} (p : W ⟶ line k) [IsOpenImmersion p]
    (f : Polynomial k) :
    chartRing k p ⊤ (algebraMap (Polynomial k) (Functions k (imageOpen k p ⊤)) f) =
      p.appTop ((Scheme.ΓSpecIso (.of (Polynomial k))).inv f) := by
  rw [chartRing_polynomial]
  change W.presheaf.map (𝟙 (op ⊤)) _ = _
  rw [W.presheaf.map_id]
  rfl

def zeroLaurent : Functions k (imageOpen k p₀ ⊤) ≃ₐ[k] L where
  __ := (chartRing k p₀ ⊤).trans (Twist.coeff k)
  commutes' a := by
    change Twist.coeff k (chartRing k p₀ ⊤ (algebraMap (Polynomial k) _ (Polynomial.C a))) = _
    rw [chartRing_top]
    exact (first_polynomial k (Polynomial.C a)).trans
      ((Polynomial.toLaurent_C a).trans (LaurentPolynomial.C_eq_algebraMap a))

def infinityLaurent : Functions k (imageOpen k p₁ ⊤) ≃ₐ[k] L :=
  (exchange k _ _ (sameBase_projections k) ⊤).trans ((zeroLaurent k).trans invert)

theorem zeroLaurent_polynomial (f : Polynomial k) :
    zeroLaurent k (algebraMap (Polynomial k) _ f) = f.toLaurent := by
  change Twist.coeff k (chartRing k p₀ ⊤ (algebraMap (Polynomial k) _ f)) = _
  rw [chartRing_top]
  exact first_polynomial k f

theorem infinityLaurent_polynomial (f : Polynomial k) :
    infinityLaurent k (algebraMap (Polynomial k) _ f) = f.toLaurent := by
  change invert (Twist.coeff k (chartRing k p₀ ⊤ ((chartRing k p₀ ⊤).symm
    (chartRing k p₁ ⊤ (algebraMap (Polynomial k) _ f))))) = _
  rw [RingEquiv.apply_symm_apply, chartRing_top]
  exact (congrArg invert (second_polynomial k f)).trans (involutive_invert _)

variable [CharZero k]

def readLaurent {W : Scheme.{u}} (p : W ⟶ line k) [IsOpenImmersion p]
    (e : Functions k (imageOpen k p ⊤) ≃ₐ[k] L) (n : ℕ) :
    PullSections k p ⊤ n ≃ orderLe k L n :=
  (chartSection k p ⊤ n).trans
    ((operator k _ n).toEquiv.trans (boundedChange k e n).toEquiv)

theorem readLaurent_cross {n : ℕ} (x : PullSections k p₁ ⊤ n) :
    (readLaurent k p₀ (zeroLaurent k) n ((inversionIso k n).hom.val.app (op ⊤) x)).val =
      GLCLaurent.conjugate k (readLaurent k p₁ (infinityLaurent k) n x).val := by
  change conjugation k (zeroLaurent k)
    (operator k _ n (chartSection k p₀ ⊤ n
      (cross k _ _ (sameBase_projections k) ⊤ x))).val =
    GLCLaurent.conjugate k (conjugation k (infinityLaurent k)
      (operator k _ n (chartSection k p₁ ⊤ n x)).val)
  rw [cross_read, operator_transport]
  refine LinearMap.ext fun q => ?_
  rw [conjugation_apply, conjugation_apply, GLCLaurent.conjugate_apply, conjugation_apply]
  simp only [infinityLaurent, AlgEquiv.trans_apply, AlgEquiv.symm_trans_apply,
    LaurentPolynomial.invert_symm]
  rw [involutive_invert, involutive_invert]

def infinitySquare : PullSections k p₁ ⊤ 2 :=
  (readLaurent k p₁ (infinityLaurent k) 2).symm
    ⟨(GLCLaurent.deriv k).toLinearMap ^ 2, (laurent_order k 2 _).mpr (by
      rw [pow_two]
      exact GLCLaurent.order_mul k (GLCLaurent.order_deriv k) (GLCLaurent.order_deriv k))⟩

theorem inversionIso_square :
    (readLaurent k p₀ (zeroLaurent k) 2
      ((inversionIso k 2).hom.val.app (op ⊤) (infinitySquare k))).val =
      GLCLaurent.term k 2 (T 4) + GLCLaurent.term k 1 (T 3 + T 3) := by
  rw [readLaurent_cross, infinitySquare, Equiv.apply_symm_apply]
  exact GLCLaurent.conjugate_deriv_sq k

end
end GLCOperatorSheaf
