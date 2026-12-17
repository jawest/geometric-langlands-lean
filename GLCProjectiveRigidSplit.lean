import GLCProjectiveLineDeRhamGroups

/-! Unique normalized lifts on the two rows. Functions vanish at the origin and forms have their residue subtracted before lifting. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Rigid
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open Polynomial TwoChart DeRham Cech Sections
variable (k : Type u) [Field k]
local notation "δ₀" => sectionDifference k 0
local notation "δ₁" => sectionDifference k (-2)

/-- The augmentation on chart functions is evaluation at X = 0. -/
def atZero : Pairs k →ₗ[k] k :=
  (Polynomial.lcoeff k 0).comp ((chartCoord k Side.zero).toLinearMap.comp (LinearMap.fst _ _ _))

theorem atZero_apply (s : Pairs k) : atZero k s = (coordinate k Side.zero s.1).coeff 0 := rfl

theorem augment (a : k) : atZero k (diagonal k a) = a := by
  have h : coordinate k Side.zero (diagonal k a).1 = C a := congrArg Prod.fst (diagonal_apply k a)
  rw [atZero_apply, h]
  exact coeff_C_zero

abbrev Based := LinearMap.ker (atZero k)

def normalized : Based k ≃ₗ[k] Intersection k := by
  apply LinearEquiv.ofBijective ((δ₀).comp (Based k).subtype)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro s hs
    change δ₀ s.val = 0 at hs
    have hc : dZero k s.val = 0 := by
      refine Prod.ext hs (forms_injective k ?_)
      change δ₁ (chartD k s.val) = δ₁ 0
      rw [DeRham.square, hs, map_zero, map_zero]
    obtain ⟨a,ha⟩ := (degreeZero k).surjective ⟨s.val, LinearMap.mem_ker.mpr hc⟩
    have he : diagonal k a = s.val := congrArg Subtype.val ha
    have hz : a = 0 := (augment k a).symm.trans
      ((congrArg (atZero k) he).trans (LinearMap.mem_ker.mp s.property))
    exact Subtype.ext (he.symm.trans (by rw [hz, map_zero]; rfl))
  · intro f
    obtain ⟨s, rfl⟩ := functions_surjective k f
    refine ⟨⟨s - diagonal k (atZero k s), LinearMap.mem_ker.mpr (by
      rw [map_sub, augment, sub_self])⟩, ?_⟩
    have h : δ₀ (diagonal k (atZero k s)) = 0 :=
      congrArg Prod.fst (diagonal_closed k _)
    change δ₀ (s - _) = _
    rw [map_sub, h, sub_zero]

def liftFunction : Intersection k →ₗ[k] Pairs k :=
  (Based k).subtype.comp (normalized k).symm.toLinearMap

theorem lift_function (s : Intersection k) : δ₀ (liftFunction k s) = s :=
  (normalized k).apply_symm_apply s

theorem lift_based (s : Intersection k) : atZero k (liftFunction k s) = 0 :=
  LinearMap.mem_ker.mp ((normalized k).symm s).property

def pole : k →ₗ[k] Intersection k := LinearMap.toSpanSingleton k _ (dlog k)

theorem pole_apply (a : k) : pole k a = a • dlog k := rfl

theorem trace_pole (a : k) : residue k (pole k a) = a := by
  rw [pole_apply, map_smul, residue_dlog, smul_eq_mul, mul_one]

def regular : Intersection k →ₗ[k] LinearMap.range δ₁ :=
  (LinearMap.id - (pole k).comp (residue k)).codRestrict _ (by
    intro s
    rw [← range_dOne, range_residue, LinearMap.mem_ker]
    change residue k (s - pole k (residue k s)) = 0
    rw [map_sub, trace_pole, sub_self])

def liftForm : Intersection k →ₗ[k] Pairs k :=
  (LinearEquiv.ofInjective δ₁ (forms_injective k)).symm.toLinearMap.comp (regular k)

theorem lift_form (s : Intersection k) :
    δ₁ (liftForm k s) = s - pole k (residue k s) :=
  congrArg Subtype.val ((LinearEquiv.ofInjective δ₁ (forms_injective k)).apply_symm_apply
    (regular k s))

end
end GLC1.ProjectiveLine.Rigid
