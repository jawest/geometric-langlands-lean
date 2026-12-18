import GLCSpectralPolynomialDG

/-! # Cycle and boundary tests for a strict graded polynomial complex -/

open CategoryTheory DualNumber
namespace GLCSpectral.Koszul
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {M N : DG k} {i : ℤ}

open HomologicalComplex

variable (C : Data k V) (B : Data k W)

abbrev Z (i : ℤ) := ↥((complex C).cycles i)
abbrev H (i : ℤ) := ↥((complex C).homology i)
def readZ (z : Z C i) : V := (((complex C).iCycles i).hom z).val
def cls (z : Z C i) : H C i := ((complex C).homologyπ i).hom z

theorem read_degree (z : Z C i) : readZ C z ∈ C.gr i :=
  (((complex C).iCycles i).hom z).property

theorem read_closed (z : Z C i) : C.δ (readZ C z) = 0 := by
  have h := (complex C).iCycles_d i (i+1)
  rw [complex_d] at h
  exact congrArg (fun t => (ModuleCat.Hom.hom t z : term C (i+1)).val) h

theorem read_injective (i : ℤ) : Function.Injective (readZ C (i := i)) :=
  fun _ _ e => (ModuleCat.mono_iff_injective ((complex C).iCycles i)).mp
    inferInstance (Subtype.ext e)

theorem cls_surjective (i : ℤ) : Function.Surjective (cls C (i := i)) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

theorem realize {x : V} (hx : x ∈ C.gr i) (h : C.δ x = 0) :
    ∃ z : Z C i, readZ C z = x := by
  let K := complex C
  let S := ShortComplex.mk (K.iCycles i) (K.d i (i+1)) (K.iCycles_d i (i+1))
  have e : S.Exact := S.exact_of_f_is_kernel (K.cyclesIsKernel i (i+1)
    ((ComplexShape.up ℤ).next_eq' rfl))
  let a : K.X i := ⟨x,hx⟩
  have ha : (K.d i (i+1)).hom a = 0 := by
    rw [complex_d]
    exact Subtype.ext h
  obtain ⟨z,hz⟩ := S.moduleCat_exact_iff.mp e a ha
  exact ⟨z,congrArg Subtype.val hz⟩

theorem cls_zero (z : Z C i) :
    cls C z = 0 ↔ ∃ y ∈ C.gr (i-1), C.δ y = readZ C z := by
  let K := complex C
  let S := ShortComplex.mk (K.toCycles (i-1) i) (K.homologyπ i)
    (K.toCycles_comp_homologyπ (i-1) i)
  have e : S.Exact := S.exact_of_g_is_cokernel (K.homologyIsCokernel (i-1) i
    ((ComplexShape.up ℤ).prev_eq' (sub_add_cancel i 1)))
  have aux (j l : ℤ) (h : j+1=l) (y : K.X j) :
      readZ C ((K.toCycles j l).hom y) = C.δ y.val := by
    subst l
    change (((K.toCycles j (j+1) ≫ K.iCycles (j+1))).hom y).val = _
    rw [K.toCycles_i, complex_d]
    rfl
  constructor
  · intro h
    obtain ⟨a,ha⟩ := S.moduleCat_exact_iff.mp e z h
    exact ⟨a.val,a.property,(aux (i-1) i (sub_add_cancel _ _) a).symm.trans (congrArg (readZ C) ha)⟩
  · rintro ⟨y,hy,he⟩
    let a : K.X (i-1) := ⟨y,hy⟩
    have ha := read_injective C i ((aux (i-1) i (sub_add_cancel _ _) a).trans he)
    rw [← ha]
    exact congrArg (fun t => ModuleCat.Hom.hom t a) (K.toCycles_comp_homologyπ (i-1) i)

theorem cls_eq (x y : Z C i) :
    cls C x = cls C y ↔ ∃ a ∈ C.gr (i-1), C.δ a + readZ C x = readZ C y := by
  have h : cls C (y-x) = cls C y - cls C x := map_sub _ _ _
  have b : readZ C (y-x) = readZ C y - readZ C x := by rw [readZ, map_sub]; rfl
  rw [eq_comm, ← sub_eq_zero, ← h, cls_zero, b]
  simp only [eq_sub_iff_add_eq]

end
end GLCSpectral.Koszul
