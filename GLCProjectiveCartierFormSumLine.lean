import GLCProjectiveCartierSummandTwist

/-! The signed form sheaf uses dX/X on the overlap. To put it in
the zero-chart dX frame, multiply this coefficient by X⁻¹. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
open GLCSchemeModulePullback
namespace GLC1.ProjectiveLine.Cartier.FormSum
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
open TwoChart Direct PowerCover
open LaurentPolynomial (T)
variable (k : Type u) [Field k] (p : ℕ) [NeZero p]
local notation "L₀" => LaurentPolynomial k
local notation "F₀" => upstairs k p 1
local notation "F₁" => upstairs k p X
local notation "Ω₀" => downstairs k X
local notation "K₀" => PowerSum.modeAt k (-2)

private theorem coordinate (s : Side.{u}) :
    Forms.chartRing k s X * T (-1) = T (PowerSum.edgeDegree (-2) s) := by
  cases s
  · change toLaurent (X : k[X]) * T (-1) = T 0
    rw [toLaurent_X, ← LaurentPolynomial.T_add]
    rfl
  · change LaurentPolynomial.invert (toLaurent (X : k[X])) * T (-1) = T (-2)
    rw [toLaurent_X, LaurentPolynomial.invert_T, ← LaurentPolynomial.T_add]
    rfl

def fromLog : Data.Arrow Ω₀ K₀ where
  poly _ := LinearMap.id
  laurent := by
    change L₀ →ₗ[L₀] L₀
    exact LinearMap.mulRight L₀ (T (-1))
  compat s f := by
    change Forms.chartRing k s f * T (PowerSum.edgeDegree (-2) s) =
      Forms.chartRing k s ((show k[X] from f) * X) * T (-1)
    rw [map_mul, mul_assoc, coordinate]

def toLog : Data.Arrow K₀ Ω₀ where
  poly _ := LinearMap.id
  laurent := by
    change L₀ →ₗ[L₀] L₀
    exact LinearMap.mulRight L₀ (T 1)
  compat s f := by
    change Forms.chartRing k s ((show k[X] from f) * X) =
      Forms.chartRing k s f * T (PowerSum.edgeDegree (-2) s) * T 1
    rw [map_mul, ← coordinate, mul_assoc, mul_assoc, ← LaurentPolynomial.T_add,
      neg_add_cancel, LaurentPolynomial.T_zero, mul_one]

def signedLine : (Ω₀).glued ≅ Equalizer.sheaf k (-2) :=
  let e : (Ω₀).glued ≅ (K₀).glued :=
    ⟨(fromLog k).globalMap, (toLog k).globalMap,
      Data.Arrow.comp_id _ _ (fun _ _ => rfl), Data.Arrow.comp_id _ _ (fun _ _ => rfl)⟩
  e ≪≫ (PowerSum.twistIso k (-2) (by decide)).symm

def pushedLine : Global.term k p X ≅
    (push (Global.power k p)).obj (Equalizer.sheaf k (-2)) :=
  (push (Global.power k p)).mapIso (signedLine k)

end
end GLC1.ProjectiveLine.Cartier.FormSum
