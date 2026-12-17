import GLCTorusNormalize

/-!
# Signed concatenation and the coordinate power map

Normalized forms are multiples of ordered top wedges. Concatenate the
ordered bases, moving the left form degree past the right simplicial degree.
In bidegree (1,1) times (1,1) we check this formula on arbitrary inputs
against the front and back coface pullbacks and the alternating product.
-/

set_option warningAsError true
open CategoryTheory SimplexCategory
namespace GLCTorusAtlas
noncomputable section
universe u
variable {k : Type u} [Field k] {m n p : ℕ}

def coeff (ω : Form k n n) : k := ω (Pi.basisFun k (Fin n))

def concat (ω : Form k m m) (η : Form k n n) : Form k (m+n) (m+n) :=
  ((-1 : k)^(m*n) * coeff ω * coeff η) • volume k (m+n)

theorem concat_coeff (ω : Form k m m) (η : Form k n n) :
    coeff (concat ω η) = (-1 : k)^(m*n) * coeff ω * coeff η := by
  rw [concat, coeff, AlternatingMap.smul_apply, volume_basis, smul_eq_mul, mul_one]

theorem concat_normalized (ω : Form k m m) (η : Form k n n) :
    concat ω η ∈ normalized k (m+n) (m+n) := top_mem _

theorem volume_one (v : Fin 1 → V k 1) : volume k 1 v = v 0 0 := by
  rw [volume, Basis.det_apply, Matrix.det_fin_one, Basis.toMatrix_apply, Pi.basisFun_repr]

theorem volume_two (v : Fin 2 → V k 2) :
    volume k 2 v = v 0 0 * v 1 1 - v 1 0 * v 0 1 := by
  simp only [volume, Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply, Pi.basisFun_repr]

/-- Evaluation of a one-form on one vector. -/
def readOne (ω : Form k n 1) (v : V k n) : k := ω (fun _ => v)

theorem read_single (ω : Form k 1 1) (v : V k 1) : readOne ω v = coeff ω * v 0 := by
  have e : ω = coeff ω • volume k 1 := ω.eq_smul_basis_det _
  conv_lhs => rw [e]
  rw [readOne, AlternatingMap.smul_apply, volume_one, smul_eq_mul]

theorem front (ω : Form k 1 1) (v : V k 2) :
    readOne (pull k 1 (δ (2 : Fin 3)) ω) v = coeff ω * v 0 := by
  change readOne ω (tangent k (δ (2 : Fin 3)) v) = _
  rw [read_single, face_before _ _ _ (by decide)]
  rfl

theorem middle (ω : Form k 1 1) (v : V k 2) :
    readOne (pull k 1 (δ (1 : Fin 3)) ω) v = coeff ω * (v 0 + v 1) := by
  change readOne ω (tangent k (δ (0 : Fin 1).succ.castSucc) v) = _
  rw [read_single, face_multiply]
  rfl

theorem back (ω : Form k 1 1) (v : V k 2) :
    readOne (pull k 1 (δ (0 : Fin 3)) ω) v = coeff ω * v 1 := by
  change readOne ω (tangent k (δ (0 : Fin 3)) v) = _
  rw [read_single, face_after _ _ _ (by decide)]
  rfl

/-- The signed Alexander–Whitney product of two (1,1)-classes,
on every pair of tangent vectors. -/
theorem aw_one_one (ω η : Form k 1 1) (v : Fin 2 → V k 2) :
    concat ω η v =
      -(readOne (pull k 1 (δ (2 : Fin 3)) ω) (v 0) *
        readOne (pull k 1 (δ (0 : Fin 3)) η) (v 1) -
        readOne (pull k 1 (δ (2 : Fin 3)) ω) (v 1) *
        readOne (pull k 1 (δ (0 : Fin 3)) η) (v 0)) := by
  rw [concat, AlternatingMap.smul_apply, smul_eq_mul, front, back, front, back]
  change _ * volume k 2 v = _
  rw [volume_two]
  ring

theorem generator_square :
    concat (volume k 1) (volume k 1) = -volume k 2 := by
  ext v
  rw [concat, AlternatingMap.smul_apply, AlternatingMap.neg_apply, smul_eq_mul]
  simp [coeff, volume_basis]

theorem square_nonzero : concat (volume k 1) (volume k 1) ≠ 0 := by
  rw [generator_square, neg_ne_zero]
  exact volume_ne_zero

/-- Pull back along coordinatewise squaring, by doubling each tangent vector. -/
def square (ω : Form k n p) : Form k n p :=
  ω.compLinearMap ((2 : k) • LinearMap.id)

theorem square_scale (ω : Form k n p) : square ω = (2 : k)^p • ω := by
  ext v
  have e := ω.toMultilinearMap.map_smul_univ (fun _ => (2 : k)) v
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  exact e

theorem square_natural {a b : SimplexCategory} (f : a ⟶ b) (ω : Form k a.len p) :
    square (pull k p f ω) = pull k p f (square ω) := by
  rw [square_scale, square_scale, map_smul]

theorem square_concat (ω : Form k m m) (η : Form k n n) :
    square (concat ω η) = concat (square ω) (square η) := by
  simp only [square_scale, concat, coeff, AlternatingMap.smul_apply, smul_eq_mul,
    smul_smul, pow_add]
  congr 1
  ring

theorem square_weights :
    square (volume k 1) = (2 : k) • volume k 1 ∧
    square (concat (volume k 1) (volume k 1)) =
      (4 : k) • concat (volume k 1) (volume k 1) := by
  constructor
  · rw [square_scale, pow_one]
  · rw [square_scale]
    norm_num

end
end GLCTorusAtlas
