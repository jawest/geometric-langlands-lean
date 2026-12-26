import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.Data.Matrix.Notation

/-! An infinitesimal trace-zero matrix may have no complemented incidence submodule. -/
namespace GLCJet.Incidence
open Matrix DualNumber
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

variable {R : Type u} [CommRing R]

abbrev Plane (R : Type u) := Fin 2 → R
abbrev Mat (R : Type u) := Matrix (Fin 2) (Fin 2) R

def diagonal (t : R) : Mat R := !![t, 0; 0, -t]
def upper (t : R) : Mat R := !![0, t; 0, 0]

def incident (M : Mat R) (L : Submodule R (Plane R)) : Prop :=
  LinearMap.range M.mulVecLin ≤ L ∧ L ≤ LinearMap.ker M.mulVecLin

/-- No rank restriction. -/
def splitIncident (M : Mat R) : Prop :=
  ∃ L C : Submodule R (Plane R), IsCompl L C ∧ incident M L

/-- A split free line, with an actual unimodular generator. -/
def hasLine (M : Mat R) : Prop :=
  ∃ (x : Plane R) (p : Plane R →ₗ[R] R), p x = 1 ∧ incident M (Submodule.span R {x})

theorem line_split {M : Mat R} (h : hasLine M) : splitIncident M := by
  obtain ⟨x,p,hp,hi⟩ := h
  let L := Submodule.span R {x}
  let r : Plane R →ₗ[R] L :=
    ((LinearMap.toSpanSingleton R (Plane R) x).comp p).codRestrict L
      (fun y => Submodule.mem_span_singleton.mpr ⟨p y,rfl⟩)
  refine ⟨L,LinearMap.ker r,LinearMap.isCompl_of_proj (f := r) ?_,hi⟩
  rintro ⟨y,hy⟩
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
  apply Subtype.ext
  change p (a • x) • x = a • x
  rw [map_smul,hp,smul_eq_mul,mul_one]

theorem cone_diagonal (t : R) (h : t*t = 0) :
    (diagonal t).trace = 0 ∧ diagonal t ^ 2 = 0 := by
  constructor
  · simp [trace_fin_two, diagonal]
  · rw [sq,diagonal,mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h]

theorem cone_upper (t : R) : (upper t).trace = 0 ∧ upper t ^ 2 = 0 := by
  constructor
  · simp [trace_fin_two,upper]
  · rw [sq,upper,mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

theorem diagonal_kernel (t : R) (v : Plane R) :
    v ∈ LinearMap.ker (diagonal t).mulVecLin ↔ t • v = 0 := by
  rw [LinearMap.mem_ker]
  simp [funext_iff,Fin.forall_fin_two,diagonal,mulVec,dotProduct,Fin.sum_univ_two]

/-- The projection onto L fixes the first column, yet linearity would
send it to zero since t annihilates all of L. -/
theorem diagonal_obstruction (t : R) (ht : t ≠ 0) : ¬splitIncident (diagonal t) := by
  rintro ⟨L,C,h,hI,hK⟩
  let p := L.linearProjOfIsCompl C h
  let e : Plane R := ![1,0]
  have col : t • e ∈ L := hI ⟨e, by
    simp [funext_iff,Fin.forall_fin_two,diagonal,mulVec,dotProduct,Fin.sum_univ_two,e]⟩
  have fixed : (p (t • e) : Plane R) = t • e :=
    congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left h ⟨_,col⟩)
  rw [map_smul,Submodule.coe_smul_of_tower] at fixed
  have zero := (diagonal_kernel t _).mp (hK (p e).property)
  have he := congrFun (fixed.symm.trans zero) 0
  exact ht (by simpa [e] using he)

theorem upper_first (t : R) :
    incident (upper t) (Submodule.span R {(![1,0] : Plane R)}) := by
  constructor
  · rintro _ ⟨x,rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨t * x 1,by
      simp [funext_iff,Fin.forall_fin_two,upper,mulVec,dotProduct,Fin.sum_univ_two]⟩
  · rw [Submodule.span_singleton_le_iff_mem,LinearMap.mem_ker]
    simp [funext_iff,Fin.forall_fin_two,upper,mulVec,dotProduct,Fin.sum_univ_two]

theorem upper_line (t : R) : hasLine (upper t) :=
  ⟨![1,0],LinearMap.proj 0,rfl,upper_first t⟩

end
end GLCJet.Incidence
