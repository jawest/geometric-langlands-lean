import GLCSpencerHomLocal

/-! The two restriction maps on Hom from the actual Spencer generators. -/

namespace GLCSpencer.Compare
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

open GLCLaurent LaurentPolynomial
open GLC1.ProjectiveLine TwoChart Cech DeRham
variable (k : Type u) [Field k]
local notation "P" => Polynomial k
local notation "L" => LaurentPolynomial k
local notation "A" => GLCPolynomialWeyl.finiteOrder k
local notation "B" => GLCLaurent.finiteOrder k

def res (i : Side.{u}) : HP k →ₗ[k] HL k :=
  (readL k).symm.toLinearMap.comp
    ((Forms.chartRing k i).toLinearMap.comp (readP k).toLinearMap)

/-- Maps out of e₁ precompose by the inverse change of Spencer basis. -/
def resY : HP k →ₗ[k] HL k :=
  (pre k (L) (unscale k)).comp (res k Side.infinity)

theorem read_res (i : Side.{u}) (f : HP k) :
    readL k (res k i f) = Forms.chartRing k i (readP k f) :=
  (readL k).apply_symm_apply _

theorem read_resY (f : HP k) :
    readL k (resY k f) = -T (-2) * invert (readP k f).toLaurent := by
  have h := pre_one k (L) (unscale k) (res k Side.infinity f)
  change readL k (resY k f) = -T (-2) * readL k (res k Side.infinity f) at h
  rw [h,read_res]
  rfl

variable [CharZero k]

theorem res_zero (f : HP k) (F : A) :
    res k Side.zero f (restrict k F) = (f F).toLaurent := by
  rw [from_one (L) (res k Side.zero f) (restrict k F),from_one (P) f F]
  change (restrict k F).val (readL k (res k Side.zero f)) = (F.val (readP k f)).toLaurent
  rw [read_res]
  exact restrict_apply k F _

theorem res_infinity (f : HP k) (F : A) :
    res k Side.infinity f (restrictInfinity k F) = invert (f F).toLaurent := by
  rw [from_one (L) (res k Side.infinity f) (restrictInfinity k F),from_one (P) f F]
  change (restrictInfinity k F).val (readL k (res k Side.infinity f)) =
    invert (F.val (readP k f)).toLaurent
  rw [read_res,restrictInfinity_eq,change_val,conjugate_apply]
  change invert ((restrict k F).val (invert (invert (readP k f).toLaurent))) = _
  rw [involutive_invert,restrict_apply]

theorem res_first (f : HP k) (F : A) :
    resY k f (restrictInfinity k F * scale k) = invert (f F).toLaurent := by
  change res k Side.infinity f (restrictInfinity k F * scale k * unscale k) = _
  rw [mul_assoc,forward_inverse,mul_one,res_infinity]

theorem square_zero (f : HP k) : dl k (res k Side.zero f) = res k Side.zero (dp k f) := by
  apply (readL k).injective
  change res k Side.zero f (1 * dL k) = _
  rw [one_mul,← restrict_d,res_zero,read_res]
  change _ = (f (1 * dP k)).toLaurent
  rw [one_mul]

theorem square_infinity (f : HP k) : dl k (res k Side.infinity f) = resY k (dp k f) := by
  apply (readL k).injective
  change res k Side.infinity f (1 * dL k) = _
  rw [one_mul,infinity_back,read_resY]
  change res k Side.infinity f (unscale k • restrictInfinity k (dP k)) =
    -T (-2) * invert (f (1 * dP k)).toLaurent
  rw [map_smul,res_infinity,one_mul]
  rfl

end
end GLCSpencer.Compare
