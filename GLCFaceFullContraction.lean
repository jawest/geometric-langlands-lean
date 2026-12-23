import GLCFacePrependMap
import GLCFaceFullRepresentable

open CategoryTheory
open scoped BigOperators
namespace GLCFaceFullContraction
open GLCSimplexFaces GLCFacePrependMap GLCFaceFullRepresentable
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable (A : Type u) [CommRing A]

def zeroVertex (i : Faces) : SimplexCategory.mk 0 ⟶ i.obj :=
  SimplexCategory.Hom.mk (OrderHom.const _ 0)

theorem shift_face_last (i : Faces) (g : SimplexCategory.mk 0 ⟶ i.obj) :
    SimplexCategory.δ (1 : Fin 2) ≫ shift g = zeroVertex i := by
  apply SimplexCategory.Hom.ext
  ext x : 2
  fin_cases x
  rfl

def shiftLinear (i : Faces) (n : ℕ) :
    ((SimplexCategory.mk n ⟶ i.obj) →₀ A) →ₗ[A]
      ((SimplexCategory.mk (n+1) ⟶ i.obj) →₀ A) :=
  Finsupp.lmapDomain A A (fun g => shift g)

theorem shift_single (i : Faces) (n : ℕ) (g : SimplexCategory.mk n ⟶ i.obj) (a : A) :
    shiftLinear A i n (Finsupp.single g a) = Finsupp.single (shift g) a :=
  Finsupp.mapDomain_single

theorem boundary_shift_positive (i : Faces) (n : ℕ)
    (α : SimplexCategory.mk (n+1) ⟶ i.obj) (a : A) :
    (show (SimplexCategory.mk (n+1) ⟶ i.obj) →₀ A from
      (fullChains A i).d (n+2) (n+1) (shiftLinear A i (n+1) (Finsupp.single α a))) +
      shiftLinear A i n ((fullChains A i).d (n+1) n (Finsupp.single α a)) =
        Finsupp.single α a := by
  rw [shift_single, full_d_single, full_d_single, map_sum, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, pow_zero, one_zsmul, shift_face_zero,
    shift_face_succ, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib,
    map_zsmul, shift_single, add_assoc, neg_add_cancel, add_zero]

theorem boundary_shift_zero (i : Faces) (α : SimplexCategory.mk 0 ⟶ i.obj) (a : A) :
    (fullChains A i).d 1 0 (shiftLinear A i 0 (Finsupp.single α a)) =
      Finsupp.single α a - Finsupp.single (zeroVertex i) a := by
  rw [shift_single, full_d_single, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    shift_face_zero, shift_face_last, sub_eq_add_neg]

end
end GLCFaceFullContraction
