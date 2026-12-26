import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Span.Basic

/-! A cyclic module over A[t] killed exactly by (t) has a coordinate over A. -/
namespace GLCJet.Excess
open Polynomial
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true

variable {A M : Type u} [CommRing A] [AddCommGroup M] [Module (Polynomial A) M]
    (z : M) (hz : (X : Polynomial A) • z = 0)
    (hi : Function.Injective (fun a : A => C a • z))

include hz in
theorem axis_reduce (p : Polynomial A) : p • z = C (p.coeff 0) • z := by
  obtain ⟨q,e⟩ := X_dvd_sub_C (p := p)
  rw [← sub_eq_zero,← sub_smul,e,mul_comm,mul_smul,hz,smul_zero]

include hz hi in
theorem axis_ker (p : Polynomial A) : p • z = 0 ↔ X ∣ p := by
  rw [axis_reduce z hz,X_dvd_iff]
  have e : C (0 : A) • z = 0 := by rw [map_zero,zero_smul]
  exact ⟨fun h => hi (h.trans e.symm),fun h => h ▸ e⟩

abbrev singleAxis := ↥(Submodule.span (Polynomial A) ({z} : Set M))

def axisAction : Module A (singleAxis (A := A) z) :=
  Module.compHom _ (C : A →+* Polynomial A)

def axisMap :
    letI := axisAction (A := A) z
    A →ₗ[A] singleAxis (A := A) z := by
  letI := axisAction (A := A) z
  exact
    { toFun := fun a => ⟨C a • z,Submodule.mem_span_singleton.mpr ⟨C a,rfl⟩⟩
      map_add' := fun a b => Subtype.ext (by
        change C (a + b) • z = C a • z + C b • z
        rw [map_add,add_smul])
      map_smul' := fun a b => Subtype.ext (by
        change C (a * b) • z = C a • C b • z
        rw [map_mul,mul_smul]) }

include hz hi in
theorem axis_bijective : Function.Bijective (axisMap (A := A) z) := by
  constructor
  · intro a b e
    exact hi (congrArg Subtype.val e)
  · rintro ⟨y,hy⟩
    obtain ⟨p,hp⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨p.coeff 0,Subtype.ext ((axis_reduce z hz p).symm.trans hp)⟩

def axisEquiv (hz : (X : Polynomial A) • z = 0)
    (hi : Function.Injective (fun a : A => C a • z)) :
    letI := axisAction (A := A) z
    A ≃ₗ[A] singleAxis (A := A) z :=
  letI := axisAction (A := A) z
  LinearEquiv.ofBijective (axisMap (A := A) z) (axis_bijective z hz hi)

end
end GLCJet.Excess

/-! A polynomial coordinate independent of a given cyclic submodule. -/
namespace GLCJet.Excess
open Polynomial
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true

variable {A M : Type u} [CommRing A] [AddCommGroup M] [Module (Polynomial A) M]
    (z w : M) (hw : (X : Polynomial A) • w = 0)
    (sep : ∀ p q : Polynomial A, p • w = q • z → X ∣ p)

include hw sep in
theorem in_axis (p : Polynomial A) :
    p • w ∈ Submodule.span (Polynomial A) {z} ↔ X ∣ p := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp h
    exact sep p q hq.symm
  · rintro ⟨a,rfl⟩
    rw [mul_comm,mul_smul,hw,smul_zero]
    exact Submodule.zero_mem _

include hw sep in
theorem disjoint_axis :
    Disjoint (Submodule.span (Polynomial A) {w}) (Submodule.span (Polynomial A) {z}) := by
  rw [Submodule.disjoint_def]
  intro v hv he
  obtain ⟨p,rfl⟩ := Submodule.mem_span_singleton.mp hv
  obtain ⟨a,rfl⟩ := (in_axis z w hw sep p).mp he
  rw [mul_comm,mul_smul,hw,smul_zero]

def axisScalars (A M : Type u) [CommRing A] [AddCommGroup M] [Module (Polynomial A) M] :
    Module A M := Module.compHom M (C : A →+* Polynomial A)

def twoMap :
    letI := axisScalars A M
    (A × A) →ₗ[A] M := by
  letI := axisScalars A M
  exact
    { toFun := fun ab => C ab.1 • z + C ab.2 • w
      map_add' := fun ab cd => by
        simp only [Prod.fst_add,Prod.snd_add,map_add,add_smul]
        exact add_add_add_comm _ _ _ _
      map_smul' := fun a b => by
        change C (a * b.1) • z + C (a * b.2) • w = C a • (C b.1 • z + C b.2 • w)
        rw [map_mul,map_mul,smul_add,mul_smul,mul_smul] }

include sep in
theorem twoMap_injective (hi : Function.Injective (fun a : A => C a • z)) :
    Function.Injective (twoMap (A := A) z w) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change C a • z + C b • w = C c • z + C d • w at h
  have hh : C (b-d) • w = C (c-a) • z := by
    rw [map_sub,map_sub,sub_smul,sub_smul]
    exact (sub_eq_sub_iff_add_eq_add.mpr (by
      rw [add_comm _ (C a • z)]
      exact h))
  have dd := sep _ _ hh
  rw [X_dvd_iff,coeff_C_zero,sub_eq_zero] at dd
  subst d
  exact Prod.ext (hi (add_right_cancel h)) rfl

end
end GLCJet.Excess
