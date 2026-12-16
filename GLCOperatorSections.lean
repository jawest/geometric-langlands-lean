import GLCOperatorSheaf

/-!
# Comparison with principal localization

Identify the sections on D(g) with the previously constructed bounded
differential operators on any model of k[X,1/g]. Check the restriction
square for every inclusion D(h) ⊆ D(g) and every compatible scalar map.
-/

open CategoryTheory Opposite AlgebraicGeometry PrimeSpectrum
namespace GLCOperatorSheaf
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

open GLCPrincipal
variable (k : Type u) [Field k]
  (g : Polynomial k) (R : Type u) [CommRing R] [Algebra (Polynomial k) R]
  [IsLocalization.Away g R]

def scalars : Functions k (basicOpen g) ≃ₐ[Polynomial k] R :=
  IsLocalization.algEquiv (Submonoid.powers g) _ _

theorem scalars_res (h : Polynomial k) (S : Type u) [CommRing S]
    [Algebra (Polynomial k) S] [IsLocalization.Away h S]
    (i : basicOpen h ⟶ basicOpen g) (f : R →ₐ[Polynomial k] S)
    (p : Functions k (basicOpen g)) :
    scalars k h S (res k _ _ i p) = f (scalars k g R p) := by
  let F := (scalars k h S).toAlgHom.comp (res k _ _ i)
  let G := f.comp (scalars k g R).toAlgHom
  have e : F.toRingHom = G.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers g)
    exact RingHom.ext fun a => (F.commutes a).trans (G.commutes a).symm
  exact DFunLike.congr_fun e p

variable [CharZero k] [Algebra k R] [IsScalarTower k (Polynomial k) R]

/-- Section equivalence for an arbitrary presentation of D(g). -/
def basicOperator (n : ℕ) : Sections k (basicOpen g) n ≃ₗ[k] orderLe k R n :=
  (coordinates k (basicOpen g) n).trans
    ((LinearEquiv.piCongrRight fun _ : Fin (n+1) =>
      ((scalars k g R).restrictScalars k).toLinearEquiv).trans (coeffEquiv k R g n).symm)

theorem basicOperator_coeff {n : ℕ} (s : Sections k (basicOpen g) n) (j : Fin (n+1)) :
    coeff k R (basicOperator k g R n s).val j.val =
      scalars k g R (coordinates k (basicOpen g) n s j) :=
  congrFun ((coeffEquiv k R g n).apply_symm_apply
    (fun l => scalars k g R (coordinates k (basicOpen g) n s l))) j

theorem basicOperator_eq {n : ℕ} (s : Sections k (basicOpen g) n) :
    basicOperator k g R n s =
      boundMap k _ (equation k (basicOpen g)) R g (scalars k g R).toAlgHom n
        (operator k (basicOpen g) n s) := by
  apply coeff_ext k R g
  intro j
  rw [basicOperator_coeff, coeff_boundMap, operator_coeff]
  rfl

theorem basicOperator_apply {n : ℕ} (s : Sections k (basicOpen g) n)
    (p : Functions k (basicOpen g)) :
    (basicOperator k g R n s).val (scalars k g R p) =
      scalars k g R ((operator k (basicOpen g) n s).val p) := by
  rw [basicOperator_eq]
  exact boundMap_apply k _ (equation k (basicOpen g)) R g (scalars k g R).toAlgHom _ p

theorem basicOperator_compose {i j : ℕ} (s : Sections k (basicOpen g) i)
    (t : Sections k (basicOpen g) j) :
    basicOperator k g R (i+j) (compose k _ s t) =
      composeBound k R (basicOperator k g R i s) (basicOperator k g R j t) := by
  rw [basicOperator_eq, basicOperator_eq, basicOperator_eq, operator_compose, boundMap_compose]

/-- The horizontal maps are the actual sheaf map and the bounded operator restriction. -/
theorem basicOperator_res (h : Polynomial k) (S : Type u) [CommRing S]
    [Algebra (Polynomial k) S] [IsLocalization.Away h S] [Algebra k S]
    [IsScalarTower k (Polynomial k) S]
    (i : basicOpen h ⟶ basicOpen g) (f : R →ₐ[Polynomial k] S)
    {n : ℕ} (s : Sections k (basicOpen g) n) :
    basicOperator k h S n (sectionRes k _ _ i s) =
      boundMap k R g S h f n (basicOperator k g R n s) := by
  apply coeff_ext k S h
  intro j
  rw [basicOperator_coeff, coordinates_res, coeff_boundMap, basicOperator_coeff, scalars_res k g R h S i f]

local instance atOne : IsLocalization.Away (1 : Polynomial k) (Polynomial k) :=
  IsLocalization.away_of_isUnit_of_bijective (Polynomial k) isUnit_one Function.bijective_id

/-- Represent a polynomial differential operator as a section on D(1) = ⊤. -/
def polynomialSection {n : ℕ} (F : GLCPolynomialWeyl.finiteOrder k)
    (h : F.val ∈ GLCPolynomialWeyl.orderLe k n) :
    Sections k (basicOpen (1 : Polynomial k)) n :=
  (basicOperator k 1 (Polynomial k) n).symm ⟨F.val,(polynomial_order k n F.val).mpr h⟩

/-- The actual sheaf restriction of a polynomial operator gives its previously
constructed finite-order extension on all localized fractions. -/
theorem polynomialSection_res (i : basicOpen g ⟶ basicOpen (1 : Polynomial k))
    {n : ℕ} (F : GLCPolynomialWeyl.finiteOrder k) (h : F.val ∈ GLCPolynomialWeyl.orderLe k n) :
    forgetBound k R (basicOperator k g R n
      (sectionRes k _ _ i (polynomialSection k F h))) = GLCPrincipal.restrict k R g F := by
  rw [basicOperator_res k 1 (Polynomial k) g R i (Algebra.ofId (Polynomial k) R),
    polynomialSection, LinearEquiv.apply_symm_apply]
  rfl

end
end GLCOperatorSheaf
