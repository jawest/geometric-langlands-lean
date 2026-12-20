import GLCTorusFrame
import GLCSpectralSplitConormal
import GLCIdealResolution

/-! Character conormal and logarithmic comparison on the finite torus. -/
open GLCTorusFrame KaehlerDifferential TensorProduct CategoryTheory
open scoped TensorProduct
namespace GLCTorusConormal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
variable (k : Type u) [Field k] (n : ℕ)

def augmentation : R k n →ₐ[k] k :=
  AddMonoidAlgebra.lift k (W n) k (1 : Multiplicative (W n) →* k)

@[simp] theorem augmentation_χ (w : W n) : augmentation k n (χ k w) = 1 := by
  simp [augmentation, χ]

def ideal : Ideal (R k n) := RingHom.ker (augmentation k n).toRingHom

def equation (w : W n) : ideal k n :=
  ⟨χ k w - 1, by change augmentation k n (χ k w - 1) = 0; simp⟩

def characterClass : W n →+ (ideal k n).Cotangent where
  toFun w := (ideal k n).toCotangent (equation k n w)
  map_zero' := by
    have e : equation k n 0 = 0 := by
      apply Subtype.ext
      change χ k (0 : W n) - 1 = 0
      rw [χ_zero, sub_self]
    rw [e, map_zero]
  map_add' v w := by
    rw [← map_add]
    apply (Ideal.toCotangent_eq _).2
    have e : ((equation k n (v+w) - (equation k n v + equation k n w) : ideal k n) : R k n) =
        (χ k v - 1) * (χ k w - 1) := by
      change χ k (v+w) - 1 - (χ k v - 1 + (χ k w - 1)) = _
      rw [χ_add]
      ring
    change ((equation k n (v+w) - (equation k n v + equation k n w) : ideal k n) : R k n) ∈ ideal k n ^ 2
    rw [e, pow_two]
    exact Ideal.mul_mem_mul (equation k n v).property (equation k n w).property

theorem characterClass_read (w : W n) : characterClass k n w = (ideal k n).toCotangent (equation k n w) := rfl

variable {m : ℕ} (L : W n →+ W m)

def pull : R k n →ₐ[k] R k m := AddMonoidAlgebra.mapDomainAlgHom k k L

theorem pull_χ (w : W n) : pull k n L (χ k w) = χ k (L w) := by
  simp [pull, χ]

theorem augmentation_pull : (augmentation k m).comp (pull k n L) = augmentation k n := by
  apply AddMonoidAlgebra.algHom_ext
  intro w
  change augmentation k m (pull k n L (χ k w)) = augmentation k n (χ k w)
  rw [pull_χ, augmentation_χ, augmentation_χ]

theorem ideal_pull : ideal k n ≤ (ideal k m).comap (pull k n L).toRingHom := by
  intro x hx
  change augmentation k m (pull k n L x) = 0
  exact (DFunLike.congr_fun (augmentation_pull k n L) x).trans hx

def conormalPull : (ideal k n).Cotangent →ₗ[k] (ideal k m).Cotangent :=
  Ideal.mapCotangent _ _ (pull k n L) (ideal_pull k n L)

theorem character_pull (w : W n) :
    conormalPull k n L (characterClass k n w) = characterClass k m (L w) := by
  rw [characterClass_read, characterClass_read, conormalPull, Ideal.mapCotangent_toCotangent]
  congr 1
  apply Subtype.ext
  change pull k n L (χ k w - 1) = χ k (L w) - 1
  rw [map_sub, pull_χ, map_one]

section Coordinates

local instance (priority := 5) residue : Algebra (R k n) k := (augmentation k n).toRingHom.toAlgebra
attribute [local instance high] Semiring.toModule

local instance : IsScalarTower k (R k n) k :=
  IsScalarTower.of_algebraMap_eq (fun x => (augmentation k n).commutes x |>.symm)

def logComparison : (ideal k n).Cotangent ≃ₗ[R k n] k ⊗[R k n] Ω[R k n⁄k] :=
  GLCSpectral.SplitConormal.comparison k (R k n) k (Algebra.ofId k (R k n))
    (by ext) (fun x => ⟨x, rfl⟩)

theorem logComparison_character (w : W n) :
    logComparison k n (characterClass k n w) = (1 : k) ⊗ₜ[R k n] logWeight k w := by
  change (1 : k) ⊗ₜ[R k n] D k (R k n) (χ k w - 1) = _
  rw [map_sub, Derivation.map_one_eq_zero, sub_zero, D_χ, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  have h : χ k w • (1 : k) = 1 := by
    change augmentation k n (χ k w) * 1 = 1
    simp
  rw [h]

def coordinate (i : Fin n) : (ideal k n).Cotangent →ₗ[R k n] k :=
  (Algebra.TensorProduct.lmul' (R k n)).toLinearMap.comp
    ((TensorProduct.map LinearMap.id ((Algebra.linearMap (R k n) k).comp
      ((LinearMap.proj i).comp (coords k)))).comp (logComparison k n).toLinearMap)

theorem coordinate_character (w : W n) (i : Fin n) :
    coordinate k n i (characterClass k n w) = (w i : k) := by
  change (Algebra.TensorProduct.lmul' (R k n))
    (TensorProduct.map LinearMap.id ((Algebra.linearMap (R k n) k).comp
      ((LinearMap.proj i).comp (coords k))) (logComparison k n (characterClass k n w))) = _
  rw [logComparison_character, TensorProduct.map_tmul]
  change (1 : k) * augmentation k n (coords k (logWeight k w) i) = _
  rw [one_mul, coords_log, map_intCast]

/-- The linear projection onto the augmentation ideal. -/
def augmentDifference : R k n →ₗ[k] ideal k n where
  toFun f := ⟨f - algebraMap k (R k n) (augmentation k n f), by
    change augmentation k n (f - algebraMap k (R k n) (augmentation k n f)) = 0
    rw [map_sub, AlgHom.commutes]
    change augmentation k n f - augmentation k n f = 0
    exact sub_self _⟩
  map_add' f g := by
    apply Subtype.ext
    change f + g - algebraMap k (R k n) (augmentation k n (f+g)) =
      f - algebraMap k (R k n) (augmentation k n f) + (g - algebraMap k (R k n) (augmentation k n g))
    simp only [map_add]
    abel
  map_smul' a f := by
    apply Subtype.ext
    change a • f - algebraMap k (R k n) (augmentation k n (a • f)) =
      a • (f - algebraMap k (R k n) (augmentation k n f))
    rw [map_smul, smul_sub, Algebra.smul_def a (augmentation k n f), map_mul, ← Algebra.smul_def]
    rfl

theorem difference_character (w : W n) : augmentDifference k n (χ k w) = equation k n w := by
  apply Subtype.ext
  change χ k w - algebraMap k (R k n) (augmentation k n (χ k w)) = χ k w - 1
  rw [augmentation_χ, map_one]

theorem difference_ideal (x : ideal k n) : augmentDifference k n x = x := by
  apply Subtype.ext
  change (x : R k n) - algebraMap k (R k n) (augmentation k n x) = x.val
  have hx : augmentation k n x = 0 := x.property
  rw [hx, map_zero, sub_zero]

def axisAssemble : (Fin n → k) →ₗ[k] (ideal k n).Cotangent where
  toFun x := ∑ i, x i • characterClass k n (axis i)
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, smul_smul]

def axisRead : (ideal k n).Cotangent →ₗ[k] (Fin n → k) :=
  LinearMap.pi (fun i => (coordinate k n i).restrictScalars k)

theorem axisRead_assemble (x : Fin n → k) : axisRead k n (axisAssemble k n x) = x := by
  funext j
  change ((coordinate k n j).restrictScalars k) (∑ i, x i • characterClass k n (axis i)) = x j
  rw [map_sum, Finset.sum_eq_single j]
  · simp [coordinate_character, axis]
  · intro i _ h
    simp [coordinate_character, axis, Pi.single_eq_of_ne (Ne.symm h)]
  · simp

theorem character_in_range (w : W n) : characterClass k n w ∈ LinearMap.range (axisAssemble k n) := by
  refine ⟨fun i => (w i : k), ?_⟩
  change ∑ i, (w i : k) • characterClass k n (axis i) = characterClass k n w
  simp_rw [Int.cast_smul_eq_zsmul, ← map_zsmul]
  rw [← map_sum, decompose]

def differenceClass : R k n →ₗ[k] (ideal k n).Cotangent :=
  (((ideal k n).toCotangent).restrictScalars k).comp (augmentDifference k n)

theorem difference_in_range (f : R k n) : differenceClass k n f ∈ LinearMap.range (axisAssemble k n) := by
  induction f using AddMonoidAlgebra.induction_on with
  | hM w =>
    change (ideal k n).toCotangent (augmentDifference k n (χ k w)) ∈ _
    rw [difference_character, ← characterClass_read]
    exact character_in_range k n w
  | hadd f g hf hg =>
    rw [map_add]
    exact Submodule.add_mem _ hf hg
  | hsmul a f hf =>
    rw [map_smul]
    exact Submodule.smul_mem _ a hf

theorem axisAssemble_surjective : Function.Surjective (axisAssemble k n) := by
  intro z
  obtain ⟨x,rfl⟩ := (ideal k n).toCotangent_surjective z
  have h := difference_in_range k n x
  change (ideal k n).toCotangent (augmentDifference k n x) ∈ _ at h
  rwa [difference_ideal] at h

/-- The conormal module has the coordinate-character basis in every finite arity. -/
def conormalFrame : (Fin n → k) ≃ₗ[k] (ideal k n).Cotangent :=
  LinearEquiv.ofBijective (axisAssemble k n)
    ⟨Function.LeftInverse.injective (axisRead_assemble k n), axisAssemble_surjective k n⟩

theorem conormalFrame_read (x : (ideal k n).Cotangent) :
    (conormalFrame k n).symm x = axisRead k n x := by
  obtain ⟨y,rfl⟩ := axisAssemble_surjective k n x
  change (conormalFrame k n).symm ((conormalFrame k n) y) = _
  rw [LinearEquiv.symm_apply_apply, axisRead_assemble]

/-- Linear extension of an integer weight homomorphism to the coordinate fields. -/
def weightMatrix : (Fin n → k) →ₗ[k] (Fin m → k) where
  toFun x j := ∑ i, x i * (L (axis i) j : k)
  map_add' x y := by
    funext j
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    funext j
    simp [Finset.mul_sum, mul_assoc]

theorem matrix_on_assemble (x : Fin n → k) :
    axisRead k m (conormalPull k n L (axisAssemble k n x)) = weightMatrix k n L x := by
  funext j
  change ((coordinate k m j).restrictScalars k)
    (conormalPull k n L (∑ i, x i • characterClass k n (axis i))) = _
  rw [map_sum, map_sum]
  simp only [map_smul, character_pull]
  change ∑ i, x i * coordinate k m j (characterClass k m (L (axis i))) = _
  simp only [coordinate_character]
  rfl

theorem matrix_on_all (x : (ideal k n).Cotangent) :
    axisRead k m (conormalPull k n L x) = weightMatrix k n L (axisRead k n x) := by
  obtain ⟨y,rfl⟩ := axisAssemble_surjective k n x
  rw [matrix_on_assemble, axisRead_assemble]

abbrev TorObject := ((Tor (ModuleCat.{u} (R k n)) 1).obj (ModuleCat.of (R k n) ((R k n) ⧸ ideal k n))).obj
  (ModuleCat.of (R k n) ((R k n) ⧸ ideal k n))

/-- Chosen actual Tor class corresponding to an integral torus character. -/
def torCharacter (w : W n) : TorObject k n :=
  (GLCIdealResolution.torOneCotangent (ideal k n)).inv (characterClass k n w)

theorem tor_character_read (w : W n) :
    (GLCIdealResolution.torOneCotangent (ideal k n)).hom (torCharacter k n w) = characterClass k n w := by
  change ((GLCIdealResolution.torOneCotangent (ideal k n)).inv ≫
    (GLCIdealResolution.torOneCotangent (ideal k n)).hom) (characterClass k n w) = _
  rw [Iso.inv_hom_id]
  rfl

theorem tor_character_coordinate (w : W n) (i : Fin n) :
    coordinate k n i ((GLCIdealResolution.torOneCotangent (ideal k n)).hom (torCharacter k n w)) = (w i : k) := by
  rw [tor_character_read, coordinate_character]


end Coordinates

/-- Shear the second integer coordinate by adding the first. -/
def shear : W 2 →+ W 2 where
  toFun w i := if i = 0 then w 0 else w 0 + w 1
  map_zero' := by funext i; split <;> simp
  map_add' v w := by
    funext i
    by_cases h : i = 0
    · simp [h]
    · simp [h]; abel

def inverseShear : W 2 →+ W 2 where
  toFun w i := if i = 0 then w 0 else w 1 - w 0
  map_zero' := by funext i; split <;> simp
  map_add' v w := by
    funext i
    by_cases h : i = 0
    · simp [h]
    · simp [h]; abel

theorem inverse_shear (w : W 2) : inverseShear (shear w) = w := by
  funext i
  fin_cases i <;> simp [inverseShear, shear]

theorem shear_inverse (w : W 2) : shear (inverseShear w) = w := by
  funext i
  fin_cases i <;> simp [inverseShear, shear]

theorem shear_axis_zero : shear (axis 0 : W 2) = axis 0 + axis 1 := by
  funext i
  fin_cases i <;> simp [shear, axis]

theorem shear_axis_one : shear (axis 1 : W 2) = axis 1 := by
  funext i
  fin_cases i <;> simp [shear, axis]

theorem inverse_axis_zero : inverseShear (axis 0 : W 2) = axis 0 - axis 1 := by
  funext i
  fin_cases i <;> simp [inverseShear, axis]

theorem inverse_axis_one : inverseShear (axis 1 : W 2) = axis 1 := by
  funext i
  fin_cases i <;> simp [inverseShear, axis]

theorem shear_conormal_zero :
    conormalPull k 2 shear (characterClass k 2 (axis 0)) =
      characterClass k 2 (axis 0) + characterClass k 2 (axis 1) := by
  rw [character_pull, shear_axis_zero, map_add]

theorem shear_conormal_one :
    conormalPull k 2 shear (characterClass k 2 (axis 1)) = characterClass k 2 (axis 1) := by
  rw [character_pull, shear_axis_one]

theorem inverse_conormal_zero :
    conormalPull k 2 inverseShear (characterClass k 2 (axis 0)) =
      characterClass k 2 (axis 0) - characterClass k 2 (axis 1) := by
  rw [character_pull, inverse_axis_zero, map_sub]

theorem inverse_conormal_one :
    conormalPull k 2 inverseShear (characterClass k 2 (axis 1)) = characterClass k 2 (axis 1) := by
  rw [character_pull, inverse_axis_one]

theorem shear_coordinates :
    coordinate ℚ 2 0 (conormalPull ℚ 2 shear (characterClass ℚ 2 (axis 0))) = 1 ∧
    coordinate ℚ 2 1 (conormalPull ℚ 2 shear (characterClass ℚ 2 (axis 0))) = 1 ∧
    coordinate ℚ 2 0 (conormalPull ℚ 2 shear (characterClass ℚ 2 (axis 1))) = 0 ∧
    coordinate ℚ 2 1 (conormalPull ℚ 2 shear (characterClass ℚ 2 (axis 1))) = 1 ∧
    coordinate ℚ 2 1 (conormalPull ℚ 2 inverseShear (characterClass ℚ 2 (axis 0))) = -1 := by
  simp only [character_pull, coordinate_character, shear_axis_zero, shear_axis_one, inverse_axis_zero]
  norm_num [axis]

theorem shear_not_diagonal :
    conormalPull ℚ 2 shear (characterClass ℚ 2 (axis 0)) ≠ characterClass ℚ 2 (axis 0) := by
  intro h
  have e := congrArg (coordinate ℚ 2 1) h
  rw [shear_coordinates.2.1, coordinate_character] at e
  norm_num [axis] at e

end
end GLCTorusConormal
