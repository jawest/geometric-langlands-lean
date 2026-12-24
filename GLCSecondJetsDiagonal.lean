import GLCFirstJetsDiagonal

open Algebra TensorProduct KaehlerDifferential
namespace GLCJet.SecondDiagonal
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]

abbrev Two := A ⊗[k] A
abbrev Three := A ⊗[k] (A ⊗[k] A)

def point0 : A →ₐ[k] Three k A :=
  Algebra.TensorProduct.includeLeft

def point1 : A →ₐ[k] Three k A :=
  Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft

def point2 : A →ₐ[k] Three k A :=
  Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight

def twoMap {B : Type v} [CommRing B] [Algebra k B]
    (f g : A →ₐ[k] B) : Two k A →ₐ[k] B :=
  Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)

theorem twoMap_tmul {B : Type v} [CommRing B] [Algebra k B]
    (f g : A →ₐ[k] B) (a b : A) :
    twoMap k A f g (a ⊗ₜ[k] b) = f a * g b :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

def threeMap {C : Type v} [CommRing C] [Algebra k C]
    (f g h : A →ₐ[k] C) : Three k A →ₐ[k] C :=
  Algebra.TensorProduct.lift f (twoMap k A g h) (fun _ _ => Commute.all _ _)

theorem threeMap_tmul {C : Type v} [CommRing C] [Algebra k C]
    (f g h : A →ₐ[k] C) (a b c : A) :
    threeMap k A f g h (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = f a * (g b * h c) := by
  rw [threeMap, Algebra.TensorProduct.lift_tmul, twoMap_tmul]

def face01 : Two k A →ₐ[k] Three k A := twoMap k A (point0 k A) (point1 k A)
def face02 : Two k A →ₐ[k] Three k A := twoMap k A (point0 k A) (point2 k A)
def face12 : Two k A →ₐ[k] Three k A := twoMap k A (point1 k A) (point2 k A)

def collapse : Three k A →ₐ[k] A :=
  Algebra.TensorProduct.lift (AlgHom.id k A) (Algebra.TensorProduct.lmul' (S := A) k)
    (fun _ _ => Commute.all _ _)

theorem collapse_tmul (a b c : A) :
    collapse k A (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = a * (b * c) := by
  rw [collapse, Algebra.TensorProduct.lift_tmul]
  rfl

theorem collapse_point0 (a : A) : collapse k A (point0 k A a) = a := by
  change collapse k A (a ⊗ₜ[k] ((1 : A) ⊗ₜ[k] (1 : A))) = a
  rw [collapse_tmul, mul_one, mul_one]

theorem collapse_point1 (a : A) : collapse k A (point1 k A a) = a := by
  change collapse k A ((1 : A) ⊗ₜ[k] (a ⊗ₜ[k] (1 : A))) = a
  rw [collapse_tmul, mul_one, one_mul]

theorem collapse_point2 (a : A) : collapse k A (point2 k A a) = a := by
  change collapse k A ((1 : A) ⊗ₜ[k] ((1 : A) ⊗ₜ[k] a)) = a
  rw [collapse_tmul, one_mul, one_mul]

def totalIdeal : Ideal (Three k A) := RingHom.ker (collapse k A).toRingHom

abbrev SecondParts := (Two k A) ⧸ (KaehlerDifferential.ideal k A ^ 3)
abbrev TripleParts := (Three k A) ⧸ (totalIdeal k A ^ 3)

def tripleQuotient : Three k A →+* TripleParts k A := Ideal.Quotient.mk _

theorem compatible01 :
    (collapse k A).comp (face01 k A) = Algebra.TensorProduct.lmul' (S := A) k := by
  apply Algebra.TensorProduct.ext'
  intro a b
  change collapse k A (twoMap k A (point0 k A) (point1 k A) (a ⊗ₜ[k] b)) = a * b
  rw [twoMap_tmul, map_mul, collapse_point0, collapse_point1]

theorem compatible02 :
    (collapse k A).comp (face02 k A) = Algebra.TensorProduct.lmul' (S := A) k := by
  apply Algebra.TensorProduct.ext'
  intro a b
  change collapse k A (twoMap k A (point0 k A) (point2 k A) (a ⊗ₜ[k] b)) = a * b
  rw [twoMap_tmul, map_mul, collapse_point0, collapse_point2]

theorem compatible12 :
    (collapse k A).comp (face12 k A) = Algebra.TensorProduct.lmul' (S := A) k := by
  apply Algebra.TensorProduct.ext'
  intro a b
  change collapse k A (twoMap k A (point1 k A) (point2 k A) (a ⊗ₜ[k] b)) = a * b
  rw [twoMap_tmul, map_mul, collapse_point1, collapse_point2]

theorem mapped_cube_le (f : Two k A →ₐ[k] Three k A)
    (hf : (collapse k A).comp f = Algebra.TensorProduct.lmul' (S := A) k) :
    Ideal.map f.toRingHom (KaehlerDifferential.ideal k A ^ 3) ≤ totalIdeal k A ^ 3 := by
  rw [Ideal.map_pow]
  apply Ideal.pow_right_mono
  apply Ideal.map_le_iff_le_comap.mpr
  intro z hz
  change (collapse k A) (f z) = 0
  change (Algebra.TensorProduct.lmul' (S := A) k) z = 0 at hz
  rw [← AlgHom.comp_apply, hf]
  exact hz

def quotientFace (f : Two k A →ₐ[k] Three k A)
    (hf : (collapse k A).comp f = Algebra.TensorProduct.lmul' (S := A) k) :
    SecondParts k A →+* TripleParts k A :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk (totalIdeal k A ^ 3)).comp f.toRingHom)
    (fun _ hz => Ideal.Quotient.eq_zero_iff_mem.mpr
      ((Ideal.map_le_iff_le_comap.mp (mapped_cube_le k A f hf)) hz))

abbrev quotient01 := quotientFace k A (face01 k A) (compatible01 k A)
abbrev quotient02 := quotientFace k A (face02 k A) (compatible02 k A)
abbrev quotient12 := quotientFace k A (face12 k A) (compatible12 k A)

theorem map_cube_zero_of {C : Type v} [CommRing C] (f : Three k A →+* C)
    (N : Ideal C) (h : Ideal.map f (totalIdeal k A) ≤ N) (hn : N ^ 3 ≤ ⊥)
    (z : Three k A) (hz : z ∈ totalIdeal k A ^ 3) : f z = 0 := by
  have h3 : Ideal.map f (totalIdeal k A ^ 3) ≤ ⊥ := by
    rw [Ideal.map_pow]
    exact (Ideal.pow_right_mono h 3).trans hn
  exact Ideal.mem_bot.mp (h3 (Ideal.mem_map_of_mem _ hz))

section Eval
variable {C E : Type v} [CommRing C] [CommRing E]
  (f : Three k A →+* C) (r : C →+* E) (c : A →+* E)
  (comm : r.comp f = c.comp (collapse k A).toRingHom)
  (nil : RingHom.ker r ^ 3 ≤ ⊥)

include r c comm nil in
theorem eval_cube (z : Three k A) (hz : z ∈ totalIdeal k A ^ 3) : f z = 0 := by
  apply map_cube_zero_of k A f (RingHom.ker r) _ nil z hz
  apply Ideal.map_le_iff_le_comap.mpr
  intro v hv
  change r (f v) = 0
  change collapse k A v = 0 at hv
  change (r.comp f) v = 0
  rw [comm]
  change c (collapse k A v) = 0
  rw [hv, map_zero]

def quotientEvaluation : TripleParts k A →+* C :=
  Ideal.Quotient.lift _ f (eval_cube k A f r c comm nil)

theorem quotientEvaluation_repr (z : Three k A) :
    quotientEvaluation k A f r c comm nil (tripleQuotient k A z) = f z := rfl
end Eval

end
end GLCJet.SecondDiagonal
