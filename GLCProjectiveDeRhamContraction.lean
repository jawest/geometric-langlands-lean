import GLCProjectiveLineDeRhamGroups
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Algebra.Homology.Homotopy

/-! A signed deformation retraction of the two-chart Čech–de Rham model
onto its two constant cohomology lines. The normalization is relative to
the zero chart, not asserted natural under changes of charts. -/
namespace GLC1.ProjectiveLine.DeRham.Contraction
open CategoryTheory Polynomial KaehlerDifferential
open TwoChart Sections Cech Forms
open LaurentPolynomial (T)
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
variable (k : Type u) [Field k]

/-- Constant coefficient of the zero-chart function. -/
def readZero : Pairs k →ₗ[k] k :=
  (Polynomial.lcoeff k 0).comp ((chartCoord k Side.zero).toLinearMap.comp (LinearMap.fst _ _ _))

theorem readZero_diagonal (a : k) : readZero k (diagonal k a) = a := by
  change (coordinate k Side.zero (diagonal k a).1).coeff 0 = a
  rw [show coordinate k Side.zero (diagonal k a).1 = C a from congrArg Prod.fst (diagonal_apply k a), coeff_C_zero]

/-- Choose a linear section of the surjection of chart functions. -/
def rawSection : Intersection k →ₗ[k] Pairs k :=
  Classical.choose ((sectionDifference k 0).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (functions_surjective k)))

theorem rawSection_right (f : Intersection k) :
    sectionDifference k 0 (rawSection k f) = f := by
  have h := Classical.choose_spec ((sectionDifference k 0).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (functions_surjective k)))
  exact DFunLike.congr_fun h f

/-- Subtract the diagonal constant to normalize the section. -/
def sectionZero : Intersection k →ₗ[k] Pairs k :=
  rawSection k - (diagonal k).comp ((readZero k).comp (rawSection k))

theorem sectionZero_right (f : Intersection k) :
    sectionDifference k 0 (sectionZero k f) = f := by
  change sectionDifference k 0 (rawSection k f - diagonal k (readZero k (rawSection k f))) = f
  rw [map_sub, rawSection_right]
  have h := congrArg Prod.fst (diagonal_closed k (readZero k (rawSection k f)))
  change sectionDifference k 0 (diagonal k (readZero k (rawSection k f))) = 0 at h
  rw [h, sub_zero]

theorem sectionZero_read (f : Intersection k) : readZero k (sectionZero k f) = 0 := by
  change readZero k (rawSection k f - diagonal k (readZero k (rawSection k f))) = 0
  rw [map_sub, readZero_diagonal, sub_self]

theorem function_kernel (s : Pairs k) (h : sectionDifference k 0 s = 0) :
    s = diagonal k (readZero k s) := by
  have hd : chartD k s = 0 := forms_injective k (by rw [square, h, map_zero, map_zero])
  let x : LinearMap.ker (dZero k) := ⟨s, Prod.ext h hd⟩
  obtain ⟨a, ha⟩ := (degreeZero k).surjective x
  have e : diagonal k a = s := congrArg Subtype.val ha
  rw [← e, readZero_diagonal]

theorem sectionZero_unique (f : Intersection k) (s : Pairs k)
    (h : sectionDifference k 0 s = f) (hn : readZero k s = 0) :
    sectionZero k f = s := by
  have h' : sectionDifference k 0 (sectionZero k f - s) = 0 := by
    rw [map_sub, sectionZero_right, h, sub_self]
  have e := function_kernel k _ h'
  rw [map_sub, sectionZero_read, hn, sub_self, map_zero] at e
  exact sub_eq_zero.mp e

/-- The residue-zero subspace is exactly the image of the form difference. -/
theorem range_forms : LinearMap.range (sectionDifference k (-2)) = LinearMap.ker (residue k) :=
  (range_dOne k).symm.trans (range_residue k)

def readTop : Intersection k →ₗ[k] Intersection k :=
  LinearMap.id - (LinearMap.toSpanSingleton k _ (dlog k)).comp (residue k)

theorem readTop_apply (g : Intersection k) : readTop k g = g - residue k g • dlog k := rfl

theorem readTop_range (g : Intersection k) :
    readTop k g ∈ LinearMap.range (sectionDifference k (-2)) := by
  rw [range_forms, LinearMap.mem_ker, readTop_apply, map_sub, map_smul, residue_dlog,
    smul_eq_mul, mul_one, sub_self]

/-- Invert the injective form difference on its image. -/
def formsEquiv : Pairs k ≃ₗ[k] LinearMap.range (sectionDifference k (-2)) :=
  LinearEquiv.ofBijective (sectionDifference k (-2)).rangeRestrict
    ⟨fun _ _ h => forms_injective k (congrArg Subtype.val h),
      LinearMap.range_eq_top.mp (sectionDifference k (-2)).range_rangeRestrict⟩

def sectionTop : Intersection k →ₗ[k] Pairs k :=
  (formsEquiv k).symm.toLinearMap.comp ((readTop k).codRestrict _ (readTop_range k))

theorem sectionTop_right (g : Intersection k) :
    sectionDifference k (-2) (sectionTop k g) = g - residue k g • dlog k := by
  have h := congrArg Subtype.val ((formsEquiv k).apply_symm_apply
    (⟨readTop k g, readTop_range k g⟩ : LinearMap.range (sectionDifference k (-2))))
  exact h

theorem residue_dOne (z : Middle k) : residue k (dOne k z) = 0 := by
  apply LinearMap.mem_ker.mp
  rw [← range_residue]
  exact ⟨z, rfl⟩

def hOne : Middle k →ₗ[k] Pairs k := (sectionZero k).comp (LinearMap.fst _ _ _)

def hTwo : Intersection k →ₗ[k] Middle k := (0 : Intersection k →ₗ[k] Intersection k).prod (sectionTop k)

/-- Degree zero homotopy equation. -/
theorem contract_zero (s : Pairs k) :
    hOne k (dZero k s) = s - diagonal k (readZero k s) := by
  apply sectionZero_unique
  · rw [map_sub]
    have h := congrArg Prod.fst (diagonal_closed k (readZero k s))
    change sectionDifference k 0 (diagonal k (readZero k s)) = 0 at h
    rw [h, sub_zero]
    rfl
  · rw [map_sub, readZero_diagonal, sub_self]

/-- The sign in the middle is essential: the recovered chart form is
the original form minus the chart derivative of the function lift. -/
theorem middle_form (z : Middle k) :
    sectionTop k (dOne k z) = z.2 - chartD k (sectionZero k z.1) := by
  apply forms_injective k
  rw [sectionTop_right, residue_dOne, zero_smul, sub_zero, map_sub, square,
    sectionZero_right, dOne_apply]

theorem contract_middle (z : Middle k) :
    dZero k (hOne k z) + hTwo k (dOne k z) = z := by
  apply Prod.ext
  · change sectionDifference k 0 (sectionZero k z.1) + 0 = z.1
    rw [sectionZero_right, add_zero]
  · change chartD k (sectionZero k z.1) + sectionTop k (dOne k z) = z.2
    rw [middle_form, add_sub_cancel]

theorem contract_top (g : Intersection k) :
    dOne k (hTwo k g) = g - residue k g • dlog k := by
  rw [dOne_apply]
  change sectionDifference k (-2) (sectionTop k g) - overlapD k 0 = _
  rw [sectionTop_right, map_zero, sub_zero]

/-- The homotopy kills the included top class and squares to zero. -/
theorem top_class_homotopy : hTwo k (dlog k) = 0 := by
  apply Prod.ext
  · rfl
  · change sectionTop k (dlog k) = 0
    apply forms_injective k
    rw [sectionTop_right, residue_dlog, one_smul, sub_self, map_zero]

theorem homotopy_square (g : Intersection k) : hOne k (hTwo k g) = 0 := by
  change sectionZero k 0 = 0
  exact map_zero _

theorem homotopy_normalized (z : Middle k) : readZero k (hOne k z) = 0 :=
  sectionZero_read k z.1

/-- The positive Laurent coordinate of degree two, with no chart forms. -/
def sample : Intersection k := (overlapCoordinate k).symm (T 2)

def samplePair : Pairs k := ((chartCoord k Side.zero).symm (X^2), 0)

theorem sample_lift : sectionZero k (sample k) = samplePair k := by
  apply sectionZero_unique
  · apply (overlapCoordinate k).injective
    rw [compare_difference]
    change difference k 0 (coordinate k Side.zero (samplePair k).1,
      coordinate k Side.infinity (samplePair k).2) = overlapCoordinate k (sample k)
    rw [samplePair, sample, LinearEquiv.apply_symm_apply]
    change difference k 0 ((chartCoord k Side.zero) ((chartCoord k Side.zero).symm (X^2)),
      coordinate k Side.infinity 0) = T 2
    rw [LinearEquiv.apply_symm_apply, map_zero, difference_apply, toLaurent_X_pow,
      map_zero, map_zero, zero_mul, sub_zero]
    rfl
  · change (coordinate k Side.zero ((chartCoord k Side.zero).symm (X^2))).coeff 0 = 0
    change ((chartCoord k Side.zero) ((chartCoord k Side.zero).symm (X^2))).coeff 0 = 0
    rw [LinearEquiv.apply_symm_apply]
    simp

theorem sample_derivative :
    coordinate k Side.zero (chartD k (samplePair k)).1 = (2 : k[X]) * X := by
  change coordinate k Side.zero (localD k Side.zero ((chartCoord k Side.zero).symm (X^2))) = _
  rw [localD_apply]
  change frame k Side.zero (KaehlerDifferential.D k k[X]
    ((chartCoord k Side.zero) ((chartCoord k Side.zero).symm (X^2)))) = _
  rw [LinearEquiv.apply_symm_apply]
  simp [Forms.frame, polynomialEquiv_D, derivative_X_pow]

/-- In degree one, the negative derivative is recovered on the zero chart. -/
theorem sample_negative :
    coordinate k Side.zero (sectionTop k (dOne k (sample k, 0))).1 = -((2 : k[X]) * X) := by
  rw [middle_form]
  change coordinate k Side.zero ((0 : Pairs k) - chartD k (sectionZero k (sample k))).1 = _
  rw [sample_lift]
  change coordinate k Side.zero (0 - (chartD k (samplePair k)).1) = _
  rw [zero_sub, map_neg, sample_derivative]

end
end GLC1.ProjectiveLine.DeRham.Contraction

namespace GLC1.ProjectiveLine.DeRham.Contraction
open CategoryTheory CategoryTheory.Limits
open TwoChart Sections Cech Forms
open scoped ZeroObject
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
variable (k : Type u) [Field k]

/-- Actual cochain complex with the three signed total degrees. -/
def terms : ℕ → ModuleCat.{u} k
  | 0 => ModuleCat.of k (Pairs k)
  | 1 => ModuleCat.of k (Middle k)
  | 2 => ModuleCat.of k (Intersection k)
  | _+3 => 0

def arrows : ∀ n : ℕ, terms k n ⟶ terms k (n+1)
  | 0 => ModuleCat.ofHom (dZero k)
  | 1 => ModuleCat.ofHom (dOne k)
  | _+2 => 0

theorem arrows_sq (n : ℕ) : arrows k n ≫ arrows k (n+1) = 0 := by
  rcases n with _|_|n
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact dOne_dZero k
  · exact comp_zero
  · exact zero_comp

def complex : CochainComplex (ModuleCat.{u} k) ℕ :=
  CochainComplex.of (terms k) (arrows k) (arrows_sq k)

/-- Two residue lines, in UNshifted cochain degrees zero and two. -/
def cohomologyTerms : ℕ → ModuleCat.{u} k
  | 0 | 2 => ModuleCat.of k k
  | _ => 0

def cohomologyArrows (n : ℕ) : cohomologyTerms k n ⟶ cohomologyTerms k (n+1) := 0

theorem cohomology_sq (n : ℕ) : cohomologyArrows k n ≫ cohomologyArrows k (n+1) = 0 :=
  zero_comp

def cohomologyModel : CochainComplex (ModuleCat.{u} k) ℕ :=
  CochainComplex.of (cohomologyTerms k) (cohomologyArrows k) (cohomology_sq k)

def projectionF : ∀ n : ℕ, terms k n ⟶ cohomologyTerms k n
  | 0 => ModuleCat.ofHom (readZero k)
  | 2 => ModuleCat.ofHom (residue k)
  | _ => 0

def inclusionF : ∀ n : ℕ, cohomologyTerms k n ⟶ terms k n
  | 0 => ModuleCat.ofHom (diagonal k)
  | 2 => ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (dlog k))
  | _ => 0

def projection : complex k ⟶ cohomologyModel k :=
  CochainComplex.ofHom _ _ _ _ _ _ (projectionF k) (by
    intro n
    rcases n with _|_|_|n
    · simp [projectionF, cohomologyArrows]
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      change 0 = residue k (dOne k z)
      exact (residue_dOne k z).symm
    · simp [arrows, projectionF, cohomologyArrows]
    · simp [arrows, projectionF, cohomologyArrows])

def inclusion : cohomologyModel k ⟶ complex k :=
  CochainComplex.ofHom _ _ _ _ _ _ (inclusionF k) (by
    intro n
    rcases n with _|_|_|n
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      change dZero k (diagonal k a) = 0
      exact diagonal_closed k a
    · simp [inclusionF, cohomologyArrows]
    · simp [arrows, inclusionF, cohomologyArrows]
    · simp [arrows, inclusionF, cohomologyArrows])

theorem retract : inclusion k ≫ projection k = 𝟙 (cohomologyModel k) := by
  ext n : 1
  rcases n with _|_|_|n
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact readZero_diagonal k
  · exact (isZero_zero _).eq_of_src _ _
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change k at a
    change residue k (a • dlog k) = a
    rw [map_smul, residue_dlog, smul_eq_mul, mul_one]
  · exact (isZero_zero _).eq_of_src _ _

/-- The only nonzero homotopy components lower degree by one. -/
def homComponent : ∀ i j : ℕ, (complex k).X i ⟶ (complex k).X j
  | 1, 0 => ModuleCat.ofHom (hOne k)
  | 2, 1 => ModuleCat.ofHom (hTwo k)
  | _, _ => 0

def deformation : Homotopy (𝟙 (complex k)) (projection k ≫ inclusion k) where
  hom := homComponent k
  zero i j h := by
    rcases i with _|_|_|i <;> rcases j with _|_|_|j <;> simp_all [homComponent, ComplexShape.up_Rel]
  comm i := by
    rcases i with _|_|_|i
    · rw [Homotopy.prevD_zero_cochainComplex, add_zero, Homotopy.dNext_cochainComplex]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      change s = _
      simp only [complex, CochainComplex.of_d]
      change s = hOne k (dZero k s) + diagonal k (readZero k s)
      rw [contract_zero, sub_add_cancel]
    · rw [Homotopy.prevD_succ_cochainComplex, Homotopy.dNext_cochainComplex]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      simp only [complex, CochainComplex.of_d]
      change Middle k at z
      change z = hTwo k (dOne k z) + dZero k (hOne k z) + (0 : Middle k)
      rw [add_zero, add_comm, contract_middle]
    · rw [Homotopy.prevD_succ_cochainComplex, Homotopy.dNext_cochainComplex]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro g
      simp only [complex, CochainComplex.of_d]
      change Intersection k at g
      change g = (0 : Intersection k) + dOne k (hTwo k g) + residue k g • dlog k
      rw [zero_add, contract_top, sub_add_cancel]
    · exact (isZero_zero _).eq_of_src _ _

/-- Genuine Mathlib homotopy equivalence, not merely matching dimensions. -/
def homotopyEquiv : HomotopyEquiv (complex k) (cohomologyModel k) where
  hom := projection k
  inv := inclusion k
  homotopyHomInvId := (deformation k).symm
  homotopyInvHomId := Homotopy.ofEq (retract k)

end
end GLC1.ProjectiveLine.DeRham.Contraction
