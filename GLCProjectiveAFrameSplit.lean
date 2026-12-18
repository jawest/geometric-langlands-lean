import GLCProjectiveAFrameRing

/-! The nilpotent ideal admits two-open differences on the thickened affine chart. This only splits additive coefficients. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.AFrame
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open Polynomial TwoChart InfLine
variable {k : Type u} [Field k]
local notation "𝒪" X => SheafOfModules.unit (Scheme.ringCatSheaf X)
local notation "A" => DualNumber k[X]
local notation "T" => Spec (CommRingCat.of A)
local notation "R" => Spec (CommRingCat.of k[X])
local notation "ι₀" => fiber k

theorem square_zero (U : (T).Opens) (a b : Γ(T,U))
    (ha : reduceOn U a = 0) (hb : reduceOn U b = 0) : a * b = 0 := by
  obtain ⟨x,rfl⟩ := kernel U a ha
  obtain ⟨y,rfl⟩ := kernel U b hb
  rw [mul_mul_mul_comm, eps, ← map_mul, tiny_mul, map_zero, zero_mul]

theorem lift_unit (U : (T).Opens) (a : Γ(T,U)) (ha : IsUnit (reduceOn U a)) :
    IsUnit a := by
  let s : Thickening Γ(T,U) Γ(R,ι₀ ⁻¹ᵁ U) :=
    ⟨reduceOn U, fun x => ⟨up U x,drop_split U x⟩, square_zero U⟩
  have b : IsUnit (a * up U (ha.unit⁻¹).val) :=
    (nearOne s _ (by
      change reduceOn U (_ * _) = _
      rw [map_mul, drop_split]
      exact ha.unit.mul_inv)).isUnit
  exact isUnit_of_mul_isUnit_left b

abbrev cut {U V : (T).Opens} (h : V ≤ U) := ((T).presheaf.map (homOfLE h).op).hom

theorem drop_cut {U V : (T).Opens} (h : V ≤ U) (a : Γ(T,U)) :
    reduceOn V (cut h a) =
      (R).presheaf.map (homOfLE ((ι₀).preimage_le_preimage_of_le h)).op (reduceOn U a) :=
  CategoryTheory.congr_fun ((ι₀).naturality (homOfLE h).op) a

theorem eps_cut {U V : (T).Opens} (h : V ≤ U) : cut h (eps U) = eps V :=
  congrArg (fun u => u (tiny (1 : k[X]))) (StructureSheaf.toOpen_res A U V (homOfLE h))

theorem eps_zero (U : (T).Opens) : reduceOn U (eps U) = 0 := by
  rw [eps, drop_poly]
  exact map_zero _

theorem decompose (U V : (T).Opens) (z : Γ(T,U ⊓ V)) (hz : reduceOn _ z = 0) :
    ∃ a : Γ(T,U), ∃ b : Γ(T,V), reduceOn U a = 0 ∧ reduceOn V b = 0 ∧
      cut inf_le_left a - cut inf_le_right b = z := by
  obtain ⟨c,rfl⟩ := kernel _ z hz
  obtain ⟨x,y,h⟩ := Cohomology.partial_fractions (ι₀ ⁻¹ᵁ U) (ι₀ ⁻¹ᵁ V) (reduceOn _ c)
  refine ⟨eps U * up U x,eps V * up V y,by rw [map_mul,eps_zero,zero_mul],
    by rw [map_mul,eps_zero,zero_mul],?_⟩
  rw [map_mul, map_mul, eps_cut, eps_cut, ← mul_sub, ← sub_eq_zero, ← mul_sub]
  apply square_zero _ _ _ (eps_zero _)
  rw [map_sub, map_sub, drop_cut, drop_cut, drop_split, drop_split]
  exact sub_eq_zero.mpr h

end
end GLC1.ProjectiveLine.AFrame
