import GLCTorusProduct
import GLCSpectralYonedaMaps

/-!
# From normalized invariant determinants to the exterior augmentation

Use the ordered top wedge and the powers of the resolution shift. The
orientation correction in arity n is (−1)^(0+⋯+(n−1)), so that signed
concatenation corresponds to plain composition of even cocycles.
-/

open GLCSpectral
namespace GLCTorusAtlas
noncomputable section
universe u
set_option warningAsError true
set_option maxHeartbeats 600000
set_option autoImplicit false
variable {k : Type u} [Field k] {n m : ℕ}

def orientation (k : Type u) [Field k] : ℕ → k
  | 0 => 1
  | n+1 => orientation k n * (-1 : k)^n

theorem orientation_sq (k : Type u) [Field k] (n : ℕ) :
    orientation k n * orientation k n = 1 := by
  induction n with
  | zero => simp [orientation]
  | succ n ih =>
    rw [orientation, mul_mul_mul_comm, ih, ← mul_pow]
    simp

theorem orientation_add (k : Type u) [Field k] (m n : ℕ) :
    orientation k (m+n) = orientation k m * orientation k n * (-1 : k)^(m*n) := by
  induction n with
  | zero => simp [orientation]
  | succ n ih =>
    rw [Nat.add_succ, orientation, orientation, ih, Nat.mul_succ, pow_add, pow_add]
    ring

def orient (k : Type u) [Field k] (n : ℕ) : k ≃ k where
  toFun a := orientation k n * a
  invFun a := orientation k n * a
  left_inv a := by dsimp; rw [← mul_assoc, orientation_sq, one_mul]
  right_inv a := by dsimp; rw [← mul_assoc, orientation_sq, one_mul]

/-- The normalized diagonal is already its cohomology by totalD_zero. -/
def comparison (k : Type u) [Field k] (n : ℕ) :
    normalized k n n ≃ H k (2*n) :=
  ((topEquiv k n).toEquiv.trans (orient k n)).trans (yonedaCoord k n).symm

def toYoneda (ω : Form k n n) : H k (2*n) :=
  comparison k n ⟨ω, top_mem ω⟩

theorem toYoneda_cycle (ω : Form k n n) :
    toYoneda ω = cl k (iterateCycle n (orientation k n * coeff ω)) := rfl

theorem toYoneda_coord (ω : Form k n n) :
    yonedaCoord k n (toYoneda ω) = orientation k n * coeff ω :=
  coord_iterate n _

theorem concat_yoneda (ω : Form k m m) (η : Form k n n) :
    toYoneda (concat ω η) = yonedaMul m n (toYoneda ω) (toYoneda η) := by
  apply (yonedaCoord k (m+n)).injective
  rw [yonedaMul_coord, toYoneda_coord, toYoneda_coord, toYoneda_coord, concat_coeff,
    orientation_add]
  have e : (-1 : k)^(m*n) * (-1 : k)^(m*n) = 1 := by rw [← mul_pow]; simp
  calc
    _ = ((-1 : k)^(m*n) * (-1 : k)^(m*n)) *
      (orientation k m * coeff ω * (orientation k n * coeff η)) := by ring
    _ = _ := by rw [e, one_mul]

theorem square_yoneda (ω : Form k n n) :
    toYoneda (square ω) = restrictClass (2 : k) n (toYoneda ω) := by
  apply (yonedaCoord k n).injective
  rw [restrict_coord, toYoneda_coord, toYoneda_coord, square_scale, coeff,
    AlternatingMap.smul_apply, smul_eq_mul, mul_left_comm]
  rfl

def identityCycle (k : Type u) [Field k] : cycles k 0 :=
  ⟨LinearMap.id, by simpa using iterate_cycle k 0⟩

theorem degree_zero (k : Type u) [Field k] :
    toYoneda (volume k 0) = cl k (identityCycle k) := by
  rw [toYoneda_cycle, coeff, volume_basis, orientation, mul_one, iterateCycle, one_smul]
  rfl

theorem degree_two (k : Type u) [Field k] :
    toYoneda (volume k 1) = generator k := by
  rw [toYoneda_cycle, coeff, volume_basis, orientation, orientation, pow_zero, one_mul,
    one_mul, iterateCycle, one_smul]
  unfold generator
  apply congrArg (cl k)
  exact Subtype.ext (pow_one (GLCSpectral.step k))

theorem degree_four (k : Type u) [Field k] :
    toYoneda (volume k 2) = cl k ((-1 : k) • compose k (shiftCycle k) (shiftCycle k)) := by
  rw [toYoneda_cycle, coeff, volume_basis, orientation, orientation, orientation, pow_one,
    pow_zero, one_mul, one_mul, mul_one, iterateCycle]
  apply congrArg (cl k)
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change (-1 : k) • (GLCSpectral.step k ^ 2) x = (-1 : k) • GLCSpectral.step k (GLCSpectral.step k x)
  rw [pow_two, Module.End.mul_apply]

/-- The two minus signs cancel for the actual front/back product. -/
theorem aw_product (ω η : Form k 1 1) :
    toYoneda (concat ω η) = product k (toYoneda (n := 1) ω) (toYoneda (n := 1) η) := by
  rw [concat_yoneda]
  exact yonedaMul_product (toYoneda (n := 1) ω) (toYoneda (n := 1) η)

theorem generator_product (k : Type u) [Field k] :
    toYoneda (-volume k 2) = product k (generator k) (generator k) := by
  rw [← generator_square, aw_product, degree_two]

theorem dilation_weights (k : Type u) [Field k] :
    restrictClass (2 : k) 1 (generator k) = cl k ((2 : k) • shiftCycle k) ∧
    restrictClass (2 : k) 2 (product k (generator k) (generator k)) =
      cl k ((4 : k) • compose k (shiftCycle k) (shiftCycle k)) := by
  constructor
  · change restrictClass (2 : k) 1 (cl k (shiftCycle k)) = _
    rw [restrict_cl, pow_one]
  · change restrictClass (2 : k) 2 (cl k (compose k (shiftCycle k) (shiftCycle k))) = _
    rw [restrict_cl, show (2 : k)^2 = 4 by norm_num]

open CategoryTheory
universe v w
variable {D : Type v} [Category.{w} D] (L : DG k ⥤ D) [L.IsLocalization (qis k)]

def localizedComparison (n : ℕ) :
    normalized k n n ≃ (L.obj (point k 0) ⟶ L.obj (point k n)) :=
  (comparison k n).trans (classEquiv L n)

theorem localized_concat (ω : Form k m m) (η : Form k n n) :
    classEquiv L m (toYoneda ω) ≫ yonedaTranslated L m n (iterateCycle n (orientation k n * coeff η)) =
      classEquiv L (m+n) (toYoneda (concat ω η)) := by
  rw [concat_yoneda, toYoneda_cycle, toYoneda_cycle]
  exact classEquiv_mul L m n _ _

theorem localized_square (ω : Form k n n) :
    (pointIso L 2 0).hom ≫ (derivedRestriction L 2).map (classEquiv L n (toYoneda ω)) =
      classEquiv L n (toYoneda (square ω)) ≫ (pointIso L 2 n).hom := by
  rw [square_yoneda]
  exact restriction_square L 2 n _

theorem localized_generator :
    classEquiv L 1 (generator k) ≫ yonedaTranslated L 1 1 (shiftCycle k) =
      classEquiv L 2 (toYoneda (-volume k 2)) := by
  rw [generator_product]
  exact classEquiv_product L (shiftCycle k) (shiftCycle k)

end
end GLCTorusAtlas
