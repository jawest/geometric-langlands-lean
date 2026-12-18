import GLCProjectiveCFrameRing

/-! Two successive partial fractions remove the linear and quadratic mismatch. The second split must include the product with the first correction. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.CFrame
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart Cubic
open AFrame (LocallyLine leg leg_bijective leg_onto locally_pull)
variable {k : Type u} [Field k]
local notation "A" => (Base k)[X]
local notation "T" => Spec (CommRingCat.of A)
local notation "R" => Spec (CommRingCat.of k[X])
local notation "ι₀" => fiber k

theorem cube (U : (T).Opens) : epsilon U ^ 3 = 0 := by
  rw [epsilon, ← map_pow, ← map_pow, Cubic.cube, map_zero, map_zero]

theorem lift_unit (U : (T).Opens) (a : Γ(T,U)) (ha : IsUnit (reduceOn U a)) :
    IsUnit a := by
  let x := up U (ha.unit⁻¹).val
  have hx : reduceOn U (a*x-1) = 0 := by
    rw [map_sub,map_mul,map_one,show reduceOn U x = _ from drop_split U (ha.unit⁻¹).val]
    exact sub_eq_zero.mpr ha.unit.mul_inv
  obtain ⟨b,hb⟩ := kernel U _ hx
  have n : IsNilpotent (a*x-1) := ⟨3,by rw [hb,mul_pow,cube,zero_mul]⟩
  exact isUnit_of_mul_isUnit_left (show IsUnit (a*x) by
    simpa only [add_sub_cancel] using n.isUnit_one_add)

abbrev cut {U V : (T).Opens} (h : V ≤ U) := ((T).presheaf.map (homOfLE h).op).hom

theorem drop_cut {U V : (T).Opens} (h : V ≤ U) (a : Γ(T,U)) :
    reduceOn V (cut h a) =
      (R).presheaf.map (homOfLE ((ι₀).preimage_le_preimage_of_le h)).op (reduceOn U a) :=
  CategoryTheory.congr_fun ((ι₀).naturality (homOfLE h).op) a

theorem epsilon_cut {U V : (T).Opens} (h : V ≤ U) : cut h (epsilon U) = epsilon V :=
  congrArg (fun u => u (C (eps k))) (StructureSheaf.toOpen_res A U V (homOfLE h))

theorem epsilon_zero (U : (T).Opens) : reduceOn U (epsilon U) = 0 := by
  rw [epsilon, drop_poly]
  have g : Cotangent.project k (C (eps k)) = 0 := by
    change (C (eps k)).map (Cubic.reduce k) = _
    rw [Polynomial.map_C, Cubic.reduce,Cubic.eps,AdjoinRoot.lift_root,map_zero]
  rw [g,map_zero]

theorem separate (U V : (T).Opens) (z : Γ(T,U ⊓ V)) :
    ∃ a : Γ(T,U), ∃ b : Γ(T,V), ∃ d : Γ(T,U ⊓ V),
      z - (cut inf_le_left a - cut inf_le_right b) = epsilon _ * d := by
  obtain ⟨x,y,h⟩ := Cohomology.partial_fractions (ι₀ ⁻¹ᵁ U) (ι₀ ⁻¹ᵁ V) (reduceOn _ z)
  refine ⟨up U x,up V y,kernel _ _ ?_⟩
  rw [map_sub,map_sub,drop_cut,drop_cut,drop_split,drop_split]
  exact sub_eq_zero.mpr h.symm

theorem correction {D : Type u} [CommRing D] (e z a b c x y v : D)
    (h : e^3 = 0) (s : z - (a-b) = e*c) (t : c - a*z - (x-y) = e*v) :
    (1 - (e*a+e^2*x)) * (1+e*z) = 1 - (e*b+e^2*y) := by
  linear_combination e*s + e^2*t + (v-x*z)*h

theorem decompose (U V : (T).Opens) (z : Γ(T,U ⊓ V)) (hz : reduceOn _ z = 0) :
    ∃ a : Γ(T,U), ∃ b : Γ(T,V), reduceOn U a = 1 ∧ reduceOn V b = 1 ∧
      cut inf_le_left a * (1+z) = cut inf_le_right b := by
  obtain ⟨c,rfl⟩ := kernel _ z hz
  obtain ⟨a,b,d,h⟩ := separate U V c
  obtain ⟨x,y,v,g⟩ := separate U V (d - cut inf_le_left a * c)
  refine ⟨1 - (epsilon U*a+epsilon U^2*x), 1 - (epsilon V*b+epsilon V^2*y), ?_, ?_, ?_⟩
  · simp only [map_sub,map_one,map_add,map_mul,map_pow,epsilon_zero,zero_mul,
      zero_pow (by decide : 2 ≠ 0),add_zero,sub_zero]
  · simp only [map_sub,map_one,map_add,map_mul,map_pow,epsilon_zero,zero_mul,
      zero_pow (by decide : 2 ≠ 0),add_zero,sub_zero]
  · simp only [map_sub,map_one,map_add,map_mul,map_pow,epsilon_cut]
    exact correction _ _ _ _ _ _ _ _ (cube _) h g

end
end GLC1.ProjectiveLine.CFrame
