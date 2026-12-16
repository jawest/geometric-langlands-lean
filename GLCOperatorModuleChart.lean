import GLCOperatorModules

/-!
# The half-density right action of the coordinate derivative

On opens in the zero chart we use the bijective projection from actual
matching sections. This retains the prescribed transition on the overlap.
-/

open CategoryTheory Opposite AlgebraicGeometry GLCPrincipal
open GLC1.ProjectiveLine GLC1.ProjectiveLine.TwoChart
namespace GLCOperatorSheaf
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

variable (k : Type u) [Field k] [CharZero k]

private def affineD (A : Domain k) : Sections k A 1 :=
  (operator k A 1).symm ⟨_, order_deriv k _ (equation k A)⟩

private theorem affineD_read (A : Domain k) :
    (operator k A 1 (affineD k A)).val = (deriv k _ (equation k A)).toLinearMap := by
  rw [affineD, LinearEquiv.apply_symm_apply]

private theorem affineD_transpose (A : Domain k) :
    localTranspose k A 1 (affineD k A) = -affineD k A := by
  apply (operator k A 1).injective
  apply Subtype.ext
  rw [localTranspose_operator, map_neg, Submodule.coe_neg, affineD_read]
  simpa only [term, pow_one, map_one, one_mul, mul_one] using
    reverseAt_term k (Functions k A) (equation k A) (le_refl 1) 1

local notation "j₀" => chartMap k Side.zero
variable (U : (model k).Opens) (hu : U ≤ (chartMap k Side.zero).opensRange)

private theorem zero_bijective (h : U ≤ (j₀).opensRange) :
    Function.Bijective (atZero k (-1) U (n := 1)) :=
  zeroProjection_bijective k 1 U h (twistedIso k (-1) 1)

def halfDSection (h : U ≤ (j₀).opensRange) : TwistedSections k (-1) U 1 :=
  ((zero_bijective k U h).surjective (affineD k _)).choose

theorem halfD_transpose :
    halfTranspose k U 1 (halfDSection k U hu) = -halfDSection k U hu := by
  apply (zero_bijective k U hu).injective
  have h : atZero k (-1) U (halfDSection k U hu) = affineD k _ :=
    ((zero_bijective k U hu).surjective (affineD k _)).choose_spec
  have hn (s : TwistedSections k (-1) U 1) : atZero k (-1) U (-s) = -atZero k (-1) U s :=
    map_neg ((zeroProjection k 1 (twistedIso k (-1) 1)).val.app (op U)).hom s
  change atZero k (-1) U (transposeTo k (-1) U (-1) (by decide) _) = _
  rw [transposeTo_zero, hn, h, affineD_transpose]

def halfD (h : U ≤ (j₀).opensRange) : Operators k (-1) U :=
  embed k (-1) U 1 (halfDSection k U h)

theorem halfD_read :
    (halfD k U hu).val.1 = (deriv k _ (equation k (j₀ ⁻¹ᵁ U))).toLinearMap := by
  change (operator k _ 1 (atZero k (-1) U (halfDSection k U hu))).val = _
  rw [halfDSection, ((zero_bijective k U hu).surjective (affineD k _)).choose_spec,
    affineD_read]

private theorem affineD_res (A B : Domain k) (f : B ⟶ A) :
    sectionRes k A B f (affineD k A) = affineD k B := by
  apply (operator k B 1).injective
  apply Subtype.ext
  let s := sectionRes k A B f (affineD k A)
  suffices ∀ p, (operator k B 1 s).val (algebraMap (Polynomial k) (Functions k B) p) =
      (operator k B 1 (affineD k B)).val (algebraMap (Polynomial k) (Functions k B) p) from
    congrArg (fun F : finiteOrder k (Functions k B) => F.val) (finite_ext k _ (equation k B)
      (forgetBound k _ (operator k B 1 s)) (forgetBound k _ (operator k B 1 (affineD k B))) this)
  intro p
  dsimp only [s]
  rw [← (res k A B f).commutes p, operator_res_apply, affineD_read, affineD_read,
    Derivation.coeFn_coe, Derivation.coeFn_coe, deriv_map k _ (equation k A) _ (equation k B)]

theorem halfD_res (V : (model k).Opens) (f : V ⟶ U) :
    restrictOp k (-1) U V f (halfD k U hu) = halfD k V (f.le.trans hu) := by
  rw [halfD, restrictOp_embed, halfD]
  apply congrArg
  apply (zero_bijective k V (f.le.trans hu)).injective
  rw [atZero_res, halfDSection, halfDSection,
    ((zero_bijective k U hu).surjective (affineD k _)).choose_spec,
    ((zero_bijective k V (f.le.trans hu)).surjective (affineD k _)).choose_spec, affineD_res]

theorem halfD_exact [Nontrivial (Functions k (j₀ ⁻¹ᵁ U))] :
    halfD k U hu ∈ filtration k (-1) U 1 ∧ halfD k U hu ∉ filtration k (-1) U 0 := by
  refine ⟨⟨_,rfl⟩, ?_⟩
  rintro ⟨s,h⟩
  have hz : (halfD k U hu).val.1 ∈ orderLe k _ 0 := by
    rw [← h]
    exact (operator k _ 0 (atZero k (-1) U s)).property
  rw [halfD_read] at hz
  have he := (order_zero k _ _).mp hz (algebraMap (Polynomial k) _ Polynomial.X)
  rw [comm_X] at he
  exact one_ne_zero he

theorem halfD_reverse : reverseOp k (-1) (-1) U (by decide) (halfD k U hu) = -halfD k U hu := by
  rw [halfD, reverseOp_embed]
  change embed k (-1) U 1 (halfTranspose k U 1 _) = _
  rw [halfD_transpose, map_neg]

variable (M : SheafOfModules.{v} (ringSheaf k (-1)))

theorem halfD_action (x : M.val.obj (op U)) :
    rightAction k (-1) U ((halfSideChange k).functor.obj M) x (halfD k U hu) =
      -leftAction k (-1) U M (halfD k U hu) x := by
  change leftAction k (-1) U M (reverseOp k (-1) (-1) U (by decide) (halfD k U hu)) x = _
  rw [halfD_reverse]
  exact neg_smul (show (ringSheaf k (-1)).val.obj (op U) from halfD k U hu) x

theorem halfD_horizontal (x : M.val.obj (op U)) :
    rightAction k (-1) U ((halfSideChange k).functor.obj M) x (halfD k U hu) = 0 ↔
      leftAction k (-1) U M (halfD k U hu) x = 0 := by
  rw [halfD_action]
  exact neg_eq_zero

/-- On the regular module, acting on the identity and then evaluating
on the coordinate gives the constant −1. -/
theorem halfD_regular_X :
    let R := SheafOfModules.unit (ringSheaf k (-1))
    let t : Operators k (-1) U :=
      rightAction k (-1) U ((halfSideChange k).functor.obj R)
        (1 : Operators k (-1) U) (halfD k U hu)
    t.val.1 (algebraMap (Polynomial k) _ Polynomial.X) = -1 := by
  change (reverseOp k (-1) (-1) U (by decide) (halfD k U hu) * 1).val.1
    (algebraMap (Polynomial k) _ Polynomial.X) = -1
  rw [mul_one, halfD_reverse]
  change -((halfD k U hu).val.1 (algebraMap (Polynomial k) _ Polynomial.X)) = -1
  rw [halfD_read, Derivation.coeFn_coe, deriv_polynomial, Polynomial.derivative_X, map_one]

end
end GLCOperatorSheaf
