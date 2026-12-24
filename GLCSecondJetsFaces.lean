import GLCSecondJetsDiagonal

open Algebra TensorProduct KaehlerDifferential
namespace GLCJet.SecondDiagonal
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000
variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]

def difference (a : A) : Two k A := (1 : A) ⊗ₜ[k] a - a ⊗ₜ[k] (1 : A)
def qDifference (a : A) : SecondParts k A :=
  Ideal.Quotient.mk (KaehlerDifferential.ideal k A ^ 3) (difference k A a)

theorem quotientFace_mk (f : Two k A →ₐ[k] Three k A)
    (hf : (collapse k A).comp f = Algebra.TensorProduct.lmul' (S := A) k)
    (z : Two k A) :
    quotientFace k A f hf (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ (f z) := rfl

theorem difference_face {C : Type v} [CommRing C] [Algebra k C]
    (f g : A →ₐ[k] C) (a : A) : twoMap k A f g (difference k A a) = g a - f a := by
  simp [difference, twoMap_tmul]

theorem face01_difference (a : A) :
    quotient01 k A (qDifference k A a) =
      Ideal.Quotient.mk _ (point1 k A a - point0 k A a) := by
  rw [qDifference, quotientFace_mk]
  exact congrArg (Ideal.Quotient.mk _) (difference_face k A _ _ a)

theorem face02_difference (a : A) :
    quotient02 k A (qDifference k A a) =
      Ideal.Quotient.mk _ (point2 k A a - point0 k A a) := by
  rw [qDifference, quotientFace_mk]
  exact congrArg (Ideal.Quotient.mk _) (difference_face k A _ _ a)

theorem face12_difference (a : A) :
    quotient12 k A (qDifference k A a) =
      Ideal.Quotient.mk _ (point2 k A a - point1 k A a) := by
  rw [qDifference, quotientFace_mk]
  exact congrArg (Ideal.Quotient.mk _) (difference_face k A _ _ a)

theorem long_difference (a : A) :
    quotient02 k A (qDifference k A a) =
      quotient01 k A (qDifference k A a) + quotient12 k A (qDifference k A a) := by
  rw [face01_difference, face02_difference, face12_difference, ← map_add (Ideal.Quotient.mk (totalIdeal k A ^ 3))]
  congr 1
  abel

def secondToFirst : SecondParts k A →+* GLCJet.Diagonal.Parts k A :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (by decide : 2 ≤ 3))

theorem secondToFirst_difference (a : A) :
    secondToFirst k A (qDifference k A a) =
      GLCJet.Diagonal.right k A a - GLCJet.Diagonal.left k A a := by
  change Ideal.Quotient.mk _ (difference k A a) = _
  rw [difference, map_sub]
  rfl

end
end GLCJet.SecondDiagonal
