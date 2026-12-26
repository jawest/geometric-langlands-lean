import GLCJetBoundedBasis
namespace GLCJet.PolynomialLine.Action.Bounded
open PolyCoordinates MvPolynomial
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1800

local notation "J" => LocalChart.Jets ℚ B
local notation "L" => LocalChart.left ℚ B
local notation "P₁" => LocalChart.right ℚ B
open EtalePolynomialFaces
attribute [local instance] indices

/-- At a fixed order, out-of-range coordinates are zero. -/
def coordinate (n : ℕ) (d : Multi) : Dual.Dist n :=
  if h : d.degree ≤ n then (monomialBasis n).coord ⟨d,h⟩ else 0

theorem below (n : ℕ) (d : Multi) (hd : d.degree ≤ n) :
    coordinate n d = (monomialBasis n).dualBasis ⟨d,hd⟩ := by
  rw [coordinate,dif_pos hd,Basis.coe_dualBasis]

theorem high (n : ℕ) (d : Multi) (hd : n < d.degree) : coordinate n d = 0 := by
  rw [coordinate,dif_neg (Nat.not_le.mpr hd)]

theorem delta (n : ℕ) (d e : Multi) (hd : d.degree ≤ n) :
    coordinate n d (differenceMonomial n e) = if e = d then 1 else 0 := by
  by_cases he : e.degree ≤ n
  · rw [below n d hd,← basis_apply n ⟨e,he⟩,Basis.dualBasis_apply_self]
    simp [Subtype.ext_iff,eq_comm]
  · have h : e ≠ d := by rintro rfl; exact he hd
    rw [above _ _ (Nat.lt_of_not_ge he),map_zero,if_neg h]

theorem left_eval (n : ℕ) (d : Multi) (f : B) :
    coordinate n d (L n f) = if d.degree = 0 then f else 0 := by
  by_cases h : d.degree ≤ n
  · rw [below n d h,left]
  · rw [high n d (Nat.lt_of_not_ge h),if_neg (by omega)]; rfl

theorem right_eval (n : ℕ) (d : Multi) (f : B) :
    coordinate n d (P₁ n f) =
      if d.degree ≤ n then (Laws.Q d.degree).val f else 0 := by
  by_cases h : d.degree ≤ n
  · rw [below n d h,right,if_pos h]
  · rw [high n d (Nat.lt_of_not_ge h),if_neg h]; rfl

/-- The actual diagonal quotient map, with its left B-algebra structure. -/
def cut {m n : ℕ} (h : n ≤ m) : J m →ₐ[B] J n :=
  { actualPairRestrict ℚ B h with commutes' := fun _ => rfl }

theorem cut_left {m n : ℕ} (h : n ≤ m) (f : B) : cut h (L m f) = L n f := rfl

theorem cut_right {m n : ℕ} (h : n ≤ m) (f : B) : cut h (P₁ m f) = P₁ n f := rfl

theorem cut_monomial {m n : ℕ} (h : n ≤ m) (d : Multi) :
    cut h (differenceMonomial m d) = differenceMonomial n d := by
  rw [power,power,map_pow,jump,jump,map_sub,cut_left,cut_right]

theorem coordinate_truncation {m n : ℕ} (h : n ≤ m) (d : Multi) (hd : d.degree ≤ n) :
    (coordinate n d).comp (cut h).toLinearMap = coordinate m d := by
  apply Dual.dist_ext
  intro f
  change coordinate n d (cut h (P₁ m f)) = _
  rw [cut_right,right_eval,right_eval,if_pos hd,if_pos (hd.trans h)]

/-- Use the coordinate functional at its own degree, as for the native
coordinate operator. Here the codomain is already the operator algebra. -/
def coordinateOperator (d : Multi) : Laws.Ops :=
  Dual.realize d.degree (coordinate d.degree d)

theorem operator_eq (d : Multi) : coordinateOperator d = Laws.Q d.degree := by
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  rw [coordinateOperator,Dual.realize_apply,right_eval,if_pos le_rfl]

theorem operator_single (i : ℕ) :
    coordinateOperator (Finsupp.single 0 i) = Laws.Q i := by
  rw [operator_eq,Finsupp.degree_single]

theorem operator_eval (n : ℕ) (d : Multi) (hd : d.degree ≤ n) (f : B) :
    (coordinateOperator d).val f = coordinate n d (P₁ n f) := by
  rw [operator_eq,right_eval,if_pos hd]

theorem product (m n : ℕ) (d : Index m) (e : Index n) (b g : B) :
    Dual.realize (m+n) (Dual.compose m n (b • coordinate m d.val) (g • coordinate n e.val)) =
      (Laws.mulOperator b * coordinateOperator d.val) *
        (Laws.mulOperator g * coordinateOperator e.val) := by
  rw [below m d.val d.property,below n e.val e.property,dual_eq,dual_eq,
    Dual.realize_compose,Dual.realize_weighted,Dual.realize_weighted,operator_eq,operator_eq]
  rfl

theorem ordered (m n : ℕ) (d : Index m) (e : Index n) (b g : B) :
    Dual.realize (m+n) (Dual.compose m n (b • coordinate m d.val) (g • coordinate n e.val)) =
      ∑ p ∈ Finset.antidiagonal d.val.degree,
        Laws.mulOperator (b * (coordinateOperator (Finsupp.single 0 p.2)).val g) *
          ((p.1+e.val.degree).choose e.val.degree •
            coordinateOperator (Finsupp.single 0 (p.1+e.val.degree))) := by
  rw [product,operator_eq,operator_eq,Laws.ordered_mul]
  simp only [operator_single]

end
end GLCJet.PolynomialLine.Action.Bounded
