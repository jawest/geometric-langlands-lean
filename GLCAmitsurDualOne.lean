import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Ideal.Maps

/-! The order ideal of the unit in a projective algebra. The free
presentation of the module supplies a finite expansion at each vector.
Faithful flatness reflects the unit ideal directly. -/
noncomputable section
universe u v
set_option warningAsError true
set_option autoImplicit false

namespace GLCAmitsurDual

section
variable (A : Type u) [CommRing A] {M : Type v} [AddCommGroup M] [Module A M]

def evaluate (x : M) : (M →ₗ[A] A) →ₗ[A] A where
  toFun φ := φ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev orderIdeal (x : M) : Ideal A := LinearMap.range (evaluate A x)

theorem expand [Module.Projective A M] (x : M) :
    x ∈ orderIdeal A x • (⊤ : Submodule A M) := by
  obtain ⟨s,hs⟩ := Module.Projective.out (R := A) (P := M)
  have h := hs x
  rw [Finsupp.linearCombination_apply,Finsupp.sum] at h
  have a (i : M) : (s x) i ∈ orderIdeal A x := by
    refine LinearMap.mem_range.mpr ⟨(Finsupp.lapply i).comp s,?_⟩
    rfl
  have z : (∑ i ∈ (s x).support, (s x) i • id i) ∈
      orderIdeal A x • (⊤ : Submodule A M) := by
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem_smul (a i) (Submodule.mem_top : id i ∈ (⊤ : Submodule A M))
  rw [h] at z
  exact z

theorem order_le [Module.Projective A M] (x : M) (I : Ideal A) :
    orderIdeal A x ≤ I ↔ x ∈ I • (⊤ : Submodule A M) := by
  refine ⟨fun e => Submodule.smul_mono e le_rfl (expand A x), ?_⟩
  rintro hx _ ⟨φ,rfl⟩
  change φ x ∈ I
  refine Submodule.smul_induction_on (p := fun y => φ y ∈ I) hx ?_ ?_
  · intro a ha y _
    rw [map_smul,smul_eq_mul,mul_comm]
    exact I.mul_mem_left _ ha
  · intro y z hy hz
    rw [map_add]
    exact I.add_mem hy hz

end

variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]

theorem unit_order_le [Module.Projective A B] (I : Ideal A) :
    orderIdeal A (1 : B) ≤ I ↔ I • (⊤ : Submodule A B) = ⊤ := by
  rw [order_le,Ideal.smul_top_eq_map]
  constructor
  · intro h
    have e : I.map (algebraMap A B) = ⊤ := (Ideal.eq_top_iff_one _).mpr h
    rw [e]
    rfl
  · intro e
    rw [e]
    exact Submodule.mem_top

theorem unit_ideal_iff [Module.Projective A B] :
    orderIdeal A (1 : B) = ⊤ ↔ Module.FaithfullyFlat A B := by
  rw [Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top]
  refine ⟨fun e => ⟨inferInstance,fun I h => top_unique ?_⟩,
    fun h => h.2 _ ((unit_order_le A B _).mp le_rfl)⟩
  exact e ▸ (unit_order_le A B I).mpr h

theorem unit_ideal [Module.Projective A B] [Module.FaithfullyFlat A B] :
    LinearMap.range (evaluate A (1 : B)) = ⊤ :=
  (unit_ideal_iff A B).mpr inferInstance

theorem exists_functional [Module.Projective A B] [Module.FaithfullyFlat A B] :
    ∃ ε : B →ₗ[A] A, ε 1 = 1 :=
  (LinearMap.range_eq_top.mp (unit_ideal A B)) 1

theorem finite_presentation [Module.FinitePresentation A B] [Module.FaithfullyFlat A B] :
    ∃ ε : B →ₗ[A] A, ε 1 = 1 := by
  letI : Module.Projective A B := Module.Flat.projective_of_finitePresentation
  exact exists_functional A B

theorem finite_noetherian [IsNoetherianRing A] [Module.Finite A B]
    [Module.FaithfullyFlat A B] : ∃ ε : B →ₗ[A] A, ε 1 = 1 := by
  letI := Module.finitePresentation_of_finite A B
  exact finite_presentation A B

end GLCAmitsurDual
