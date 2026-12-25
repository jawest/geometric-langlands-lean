import GLCJetHomogeneousIdealTop
import GLCSecondJetsDiagonal

open MvPolynomial
namespace GLCJet.SecondDiagonal

noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]

/-- A successive endpoint difference has zero diagonal restriction. -/
theorem point2_sub_point1_mem_total (a : A) :
    point2 k A a - point1 k A a ∈ totalIdeal k A := by
  change collapse k A (point2 k A a - point1 k A a) = 0
  rw [map_sub, collapse_point2, collapse_point1, sub_self]

/-- Replacing the middle coefficient endpoint by the first one changes a
degree-n homogeneous expression only above order n. The successive
difference variables are not frozen. -/
theorem middle_coefficients_agree_on_top
    {σ : Type w} (coord : σ → A) (n : ℕ)
    (p : MvPolynomial σ A) (hp : p.IsHomogeneous n) :
    Ideal.Quotient.mk (totalIdeal k A ^ (n + 1))
      (eval₂Hom (point1 k A).toRingHom (fun i => point2 k A (coord i) - point1 k A (coord i)) p) =
    Ideal.Quotient.mk (totalIdeal k A ^ (n + 1))
      (eval₂Hom (point0 k A).toRingHom (fun i => point2 k A (coord i) - point1 k A (coord i)) p) := by
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  exact CoefficientJet.eval₂Hom_congr_coeff_top_ideal (totalIdeal k A)
    (point1 k A).toRingHom (point0 k A).toRingHom _
    (fun a => by
      change collapse k A (point1 k A a - point0 k A a) = 0
      rw [map_sub, collapse_point1, collapse_point0, sub_self])
    (fun i => point2_sub_point1_mem_total k A (coord i)) n p hp

end
end GLCJet.SecondDiagonal
