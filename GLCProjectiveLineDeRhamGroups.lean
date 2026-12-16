import GLCProjectiveLineDeRham
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Two-chart Čech–de Rham groups over a field

The function difference is onto, so the derivative on the intersection
adds no new boundaries in degree two. The form difference is injective.
Both statements follow from the Laurent matching calculations.
-/

open CategoryTheory Polynomial KaehlerDifferential
open LaurentPolynomial (T)
set_option warningAsError true
set_option maxHeartbeats 600000

namespace GLC1.ProjectiveLine.DeRham
noncomputable section
universe u
open TwoChart Sections Cech Forms

variable (k : Type u) [Field k]
local notation "L₀" => LaurentPolynomial k

theorem functions_surjective : Function.Surjective (sectionDifference k 0) := by
  intro f
  have h : overlapCoordinate k f ∈ LinearMap.range (difference k 0) := by
    rw [range_difference, LinearMap.mem_ker]
    funext m
    exact (lt_irrefl _ (lt_trans m.property.1 m.property.2)).elim
  rw [← compare_range] at h
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := h
  exact ⟨s, (overlapCoordinate k).injective hs⟩

theorem forms_injective : Function.Injective (sectionDifference k (-2)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro s hs
  have h : (coordinate k Side.zero s.1, coordinate k Side.infinity s.2) ∈
      LinearMap.ker (difference k (-2)) := by
    rw [LinearMap.mem_ker, ← compare_difference, hs, map_zero]
  rw [ker_difference, matching_negative k (by decide), Submodule.mem_bot] at h
  exact Prod.ext ((coordinate k Side.zero).injective
    ((congrArg Prod.fst h).trans (map_zero _).symm))
    ((coordinate k Side.infinity).injective ((congrArg Prod.snd h).trans (map_zero _).symm))

/-- Degree one vanishes. Lift the overlap function and use injectivity
on forms to recover the chart forms of the cycle. -/
theorem exact_middle : (total k).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  change dOne k x = 0 at hx
  rw [dOne_apply, sub_eq_zero] at hx
  obtain ⟨s, hs⟩ := functions_surjective k x.1
  refine ⟨s, Prod.ext hs (forms_injective k ?_)⟩
  exact (square k s).trans ((congrArg (overlapD k) hs).trans hx.symm)

theorem range_dOne : LinearMap.range (dOne k) =
    LinearMap.range (sectionDifference k (-2)) := by
  apply le_antisymm
  · rintro _ ⟨⟨f, ω⟩, rfl⟩
    obtain ⟨s, rfl⟩ := functions_surjective k f
    exact ⟨ω - chartD k s, by rw [map_sub, square]; rfl⟩
  · rintro _ ⟨ω, rfl⟩
    exact ⟨(0, ω), by rw [dOne_apply]; simp⟩

/-- The residue uses the dX frame on the intersection. -/
def residue : Intersection k →ₗ[k] k where
  toFun s := overlapCoordinate k s (-1)
  map_add' s t := by rw [map_add]; rfl
  map_smul' a s := by rw [map_smul]; rfl

theorem range_residue : LinearMap.range (dOne k) = LinearMap.ker (residue k) := by
  rw [range_dOne]
  ext s
  have h : s ∈ LinearMap.range (sectionDifference k (-2)) ↔
      overlapCoordinate k s ∈ LinearMap.range (difference k (-2)) := by
    rw [← compare_range]
    constructor
    · exact fun hs => ⟨s, hs, rfl⟩
    · rintro ⟨t, ht, he⟩
      exact (overlapCoordinate k).injective he ▸ ht
  rw [h, range_difference, LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro hs
    exact congrFun hs ⟨-1, by constructor <;> decide⟩
  · intro hs
    funext m
    have hm : m.val = -1 := by
      obtain ⟨h₁, h₂⟩ := m.property
      omega
    change overlapCoordinate k s m.val = 0
    rw [hm]
    exact hs

def dlog : Intersection k := (overlapCoordinate k).symm (T (-1))

/-- The section is the Kähler form X⁻¹ dX. -/
theorem dlog_form : (laurentFrame k).symm (overlapCoordinate k (dlog k)) =
    (T (-1) : L₀) • D k L₀ (T 1) := by
  apply (laurentFrame k).injective
  rw [LinearEquiv.apply_symm_apply, dlog, LinearEquiv.apply_symm_apply, map_smul,
    laurentFrame_dX, smul_eq_mul, mul_one]

theorem residue_dlog : residue k (dlog k) = 1 := by
  change overlapCoordinate k ((overlapCoordinate k).symm (T (-1))) (-1) = 1
  rw [LinearEquiv.apply_symm_apply]
  simp [LaurentPolynomial.T_apply]

abbrev Second := Intersection k ⧸ LinearMap.range (dOne k)

def degreeTwo : Second k ≃ₗ[k] k :=
  (Submodule.quotEquivOfEq _ _ (range_residue k)).trans
    ((residue k).quotKerEquivOfSurjective (by
      intro a
      exact ⟨a • dlog k, by rw [map_smul, residue_dlog, smul_eq_mul, mul_one]⟩))

theorem degreeTwo_mk (s : Intersection k) :
    degreeTwo k (Submodule.Quotient.mk s) = overlapCoordinate k s (-1) := rfl

theorem degreeTwo_dlog : degreeTwo k (Submodule.Quotient.mk (dlog k)) = 1 :=
  residue_dlog k

/-- Constant functions in both charts. -/
def diagonal : k →ₗ[k] Pairs k :=
  ((chartCoord k Side.zero).symm.toLinearMap.comp (Algebra.linearMap k k[X])).prod
    ((chartCoord k Side.infinity).symm.toLinearMap.comp (Algebra.linearMap k k[X]))

theorem diagonal_apply (a : k) :
    (coordinate k Side.zero (diagonal k a).1, coordinate k Side.infinity (diagonal k a).2) =
      (C a, C a) :=
  Prod.ext ((chartCoord k Side.zero).apply_symm_apply (C a))
    ((chartCoord k Side.infinity).apply_symm_apply (C a))

theorem diagonal_closed (a : k) : dZero k (diagonal k a) = 0 := by
  have h : sectionDifference k 0 (diagonal k a) = 0 := by
    apply (overlapCoordinate k).injective
    rw [compare_difference, diagonal_apply, difference_apply, LaurentPolynomial.T_zero,
      mul_one, toLaurent_C, LaurentPolynomial.invert_C, sub_self, map_zero]
  refine Prod.ext h (forms_injective k ?_)
  change sectionDifference k (-2) (chartD k (diagonal k a)) = sectionDifference k (-2) 0
  rw [square, h, map_zero, map_zero]

private theorem cycle_matching (x : LinearMap.ker (dZero k)) :
    (coordinate k Side.zero x.val.1, coordinate k Side.infinity x.val.2) ∈ matching k 0 := by
  have h : sectionDifference k 0 x.val = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp x.property)
  rw [← ker_difference, LinearMap.mem_ker, ← compare_difference, h, map_zero]

private theorem diagonal_bijective :
    Function.Bijective ((diagonal k).codRestrict (LinearMap.ker (dZero k))
      (fun a => diagonal_closed k a)) := by
  constructor
  · intro a b h
    have he : diagonal k a = diagonal k b := congrArg Subtype.val h
    have ha := diagonal_apply k a
    rw [he, diagonal_apply] at ha
    exact C_injective (congrArg Prod.fst ha.symm)
  · intro x
    let p := coordinate k Side.zero x.val.1
    have hp : p.natDegree ≤ 0 := by
      by_cases h : p = 0
      · simp [h]
      exact_mod_cast matching_bound (cycle_matching k x) h
    let a := p.coeff 0
    let t : LinearMap.ker (dZero k) := ⟨diagonal k a, diagonal_closed k a⟩
    have h : (⟨_, cycle_matching k t⟩ : matching k 0) = ⟨_, cycle_matching k x⟩ := by
      apply matching_ext
      exact (congrArg Prod.fst (diagonal_apply k a)).trans (eq_C_of_natDegree_le_zero hp).symm
    have he := congrArg Subtype.val h
    exact ⟨a, Subtype.ext (Prod.ext ((coordinate k Side.zero).injective (congrArg Prod.fst he))
      ((coordinate k Side.infinity).injective (congrArg Prod.snd he)))⟩

def degreeZero : k ≃ₗ[k] LinearMap.ker (dZero k) :=
  LinearEquiv.ofBijective _ (diagonal_bijective k)

theorem degreeZero_apply (a : k) : (degreeZero k a).val = diagonal k a := rfl

end
end GLC1.ProjectiveLine.DeRham
