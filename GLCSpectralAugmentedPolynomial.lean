import GLCSpectralCoefficientModel
import GLCSpectralPeriodAction

/-! # Hom to the augmentation is the polynomial complex, with the actual period acting by X -/

open CategoryTheory DualNumber
namespace GLCSpectral.Koszul
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {M N : DG k} {i : ℤ}

open scoped Polynomial
variable (k : Type u) [Field k]

def coefficients : k[X] →ₗ[k] Seq (point k 0) where
  toFun p := p.coeff
  map_add' _ _ := by funext; exact Polynomial.coeff_add _ _ _
  map_smul' a p := by funext; exact Polynomial.coeff_smul _ _ _

theorem point_degree (x : Seq (point k 0)) :
    x ∈ rows (point k 0) i ↔ ∀ n : ℕ, i ≠ 2*n → x n = 0 := by
  rw [row_iff]
  apply forall_congr'
  intro n
  rw [show (point k 0).M = shifted k 0 from rfl, shifted_degree]
  exact imp_congr (by omega) Iff.rfl

theorem point_zero (x : Seq (point k 0)) : boundary (point k 0) x = 0 := by
  funext n
  change (0:k) - 0 = 0
  rw [sub_zero]

def augModel : Model (hom (point k 0)) k[X] where
  read := coefficients k
  inj := fun _ _ h => Polynomial.ext (congrFun h)
  full j y h := by
    obtain ⟨p,hp⟩ := finite_coeff (k := k) y j.toNat
      (fun n hn => (point_degree k y).mp h n (by omega))
    exact ⟨p,funext hp⟩
  d := 0
  t := LinearMap.mul k k[X] Polynomial.X
  chain x := (map_zero (coefficients k)).trans (point_zero k (coefficients k x)).symm
  variableMap x := by
    funext n
    cases n with
    | zero => exact Polynomial.coeff_X_mul_zero _
    | succ n => exact Polynomial.coeff_X_mul _ n

theorem augmentation_iso : IsIso (induced (expansion (augModel k))) := expansion_iso _

theorem regular_action (p q : k[X]) : action (model (augModel k)) p q = p*q :=
  multiplication_action _ (fun _ => rfl) p q

theorem variable_degree (n : ℕ) :
    Polynomial.X ^ n ∈ (model (augModel k)).gr (2*n) := by
  apply (point_degree k _).mpr
  intro m hm
  change (Polynomial.X ^ n : k[X]).coeff m = 0
  simp [Polynomial.coeff_X_pow,show m ≠ n by omega, show n ≠ m by omega]

theorem period_on_polynomials (x : Seq (resolved k)) (hc : boundary (resolved k) x = 0)
    (p : k[X]) (e : (post (augmentation k)).f x = coefficients k p) :
    (post (shiftedAug k 1)).f ((post (periodMap k)).f x) =
      coefficients k (Polynomial.X * p) := by
  rw [period_square k x hc, e, action_X]
  exact ((augModel k).variableMap p).symm

theorem identity_value :
    (post (augmentation k)).f (values (M := resolved k) LinearMap.id) = coefficients k 1 := by
  funext n
  change proj k (gen k n) = (1 : k[X]).coeff n
  simp [proj, coeff, gen, Finsupp.single_apply, Polynomial.coeff_one]
  split <;> rfl

theorem period_generator :
    (post (shiftedAug k 1)).f ((post (periodMap k)).f
      (values (M := resolved k) LinearMap.id)) = coefficients k Polynomial.X := by
  have hc : boundary (resolved k) (values (M := resolved k) LinearMap.id) = 0 := by
    funext n
    cases n with
    | zero => rw [boundary_zero]; exact (d_gen k).1
    | succ n => rw [boundary_succ]; exact sub_eq_zero.mpr ((d_gen k).2 n)
  simpa only [mul_one] using period_on_polynomials k _ hc 1 (identity_value k)

end
end GLCSpectral.Koszul
