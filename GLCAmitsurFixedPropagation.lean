import GLCAmitsurSignedFaces

/-! Common maps from the degree-zero equalizer into a strictly
cosemisimplicial row. This does not assert effective descent. -/
open CategoryTheory TensorProduct
open scoped TensorProduct BigOperators
namespace GLCAmitsurFixedPropagation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable (A : Type u) [CommRing A]

structure Faces where
  obj : ℕ → ModuleCat.{u} A
  face : (n : ℕ) → Fin (n+2) → obj n →ₗ[A] obj (n+1)
  face_comm (n : ℕ) (i j : Fin (n+2)) (hij : i ≤ j) :
    (face (n+1) j.succ).comp (face n i) =
      (face (n+1) i.castSucc).comp (face n j)

namespace Faces

variable {A} (D : Faces A)

def fixed : Submodule A (D.obj 0) :=
  LinearMap.ker (D.face 0 0 - D.face 0 1)

theorem fixed_eq (x : D.fixed) : D.face 0 0 x = D.face 0 1 x := by
  have h : (D.face 0 0 - D.face 0 1) x = 0 := x.property
  exact sub_eq_zero.mp h

/-- Transport a fixed element along the front coface in every degree. -/
def fromFixed : (n : ℕ) → D.fixed →ₗ[A] D.obj n
  | 0 => (D.fixed).subtype
  | n+1 => (D.face n 0).comp (fromFixed n)

/-- Equalization at degree zero propagates to every coface of every stage. -/
theorem face_fromFixed (n : ℕ) (i : Fin (n+2)) :
    (D.face n i).comp (D.fromFixed n) = D.fromFixed (n+1) := by
  induction n with
  | zero =>
    fin_cases i
    · rfl
    · apply LinearMap.ext
      intro x
      exact (D.fixed_eq x).symm
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change (D.face (n+1) j.succ).comp ((D.face n 0).comp (D.fromFixed n)) =
        (D.face (n+1) 0).comp (D.fromFixed (n+1))
      rw [← LinearMap.comp_assoc, D.face_comm n 0 j (Fin.zero_le j)]
      change ((D.face (n+1) 0).comp (D.face n j)).comp (D.fromFixed n) = _
      rw [LinearMap.comp_assoc, ih j]

theorem face_fromFixed_apply (n : ℕ) (i : Fin (n+2)) (x : D.fixed) :
    D.face n i (D.fromFixed n x) = D.fromFixed (n+1) x :=
  LinearMap.congr_fun (D.face_fromFixed n i) x

end Faces

open GLCAmitsurCofaceAlgebra GLCAmitsurSignedFaces

/-- A strict A-linear row, with the actual higher-stage scalar actions and
semilinearity along the insertions. -/
structure SemilinearFaces (B : Type u) [CommRing B] [Algebra A B] extends Faces A where
  action (n : ℕ) : power A B (n+1) →ₐ[A] Module.End A (obj n)
  respects (n : ℕ) (i : Fin (n+2)) (p : power A B (n+1)) (x : obj n) :
    face n i (action n p x) = action (n+1) (GLCAmitsurCofaceAlgebra.face A B (n+1) i p) (face n i x)

namespace SemilinearFaces
variable {A} {B : Type u} [CommRing B] [Algebra A B] (D : SemilinearFaces A B)
local notation "M" => ModuleCat.of A D.toFaces.fixed

/-- The unique A-linear map reading a stage scalar on a propagated fixed element. -/
def compare (n : ℕ) : power A B (n+1) ⊗[A] M →ₗ[A] D.obj n :=
  TensorProduct.lift
    { toFun := fun p => (D.action n p).comp (D.toFaces.fromFixed n)
      map_add' := fun p r => by
        ext x
        simp only [map_add, LinearMap.comp_apply, LinearMap.add_apply]
      map_smul' := fun a p => by
        ext x
        simp only [map_smul, LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply] }

theorem compare_tmul (n : ℕ) (p : power A B (n+1)) (x : M) :
    compare D n (p ⊗ₜ[A] x) = D.action n p (D.toFaces.fromFixed n x) := rfl

/-- The fixed-part comparison intertwines each individual semilinear
coface, not merely their signed sum. -/
theorem compare_face (n : ℕ) (i : Fin (n+2)) :
    (D.face n i).comp (compare D n) =
      (compare D (n+1)).comp ((GLCAmitsurCofaceAlgebra.face A B (n+1) i).toLinearMap.rTensor M) := by
  apply TensorProduct.ext'
  intro p x
  change D.face n i (compare D n (p ⊗ₜ[A] x)) =
    compare D (n+1) ((GLCAmitsurCofaceAlgebra.face A B (n+1) i p) ⊗ₜ[A] x)
  rw [compare_tmul, compare_tmul, D.respects, D.toFaces.face_fromFixed_apply]

def differential (n : ℕ) : D.obj n →ₗ[A] D.obj (n+1) :=
  ∑ i : Fin (n+2), (-1 : A)^i.val • D.face n i

theorem compare_differential (n : ℕ) :
    (differential D n).comp (compare D n) =
      (compare D (n+1)).comp (algebraAlternating A B M (n+1)) := by
  apply LinearMap.ext
  intro z
  change differential D n (compare D n z) =
    compare D (n+1) (algebraAlternating A B M (n+1) z)
  simp only [differential, algebraAlternating, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact congrArg ((-1 : A)^i.val • ·) (LinearMap.congr_fun (compare_face D n i) z)

def compareRow (n : ℕ) :
    GLCAmitsurAllDegrees.term A B M (n+1) →ₗ[A] D.obj n :=
  (compare D n).comp (coefficientTensor A B M (n+1)).symm.toLinearMap

theorem compareRow_differential (n : ℕ) (x : GLCAmitsurAllDegrees.term A B M (n+1)) :
    differential D n (compareRow D n x) =
      compareRow D (n+1) (GLCAmitsurAllDegrees.δ A B M (n+1) x) := by
  let z := (coefficientTensor A B M (n+1)).symm x
  have h := LinearMap.congr_fun (compare_differential D n) z
  change differential D n (compare D n z) =
    compare D (n+1) (algebraAlternating A B M (n+1) z) at h
  have hz := LinearMap.congr_fun (coefficientTensor_alternating A B M (n+1)) z
  change coefficientTensor A B M (n+1+1) (algebraAlternating A B M (n+1) z) =
    GLCAmitsurAllDegrees.δ A B M (n+1) (coefficientTensor A B M (n+1) z) at hz
  rw [(coefficientTensor A B M (n+1)).apply_symm_apply x] at hz
  change differential D n (compare D n z) =
    compare D (n+1) ((coefficientTensor A B M (n+1+1)).symm
      (GLCAmitsurAllDegrees.δ A B M (n+1) x))
  rw [h, ← hz, LinearEquiv.symm_apply_apply]

/-- All positive-column rows are exact once the naturally constructed
fixed-part comparisons are bijections. The bijectivity is a separate
descent input, not built into the definition of the row. -/
theorem exact_differential [Module.FaithfullyFlat A B]
    (hc : ∀ n, Function.Bijective (compare D n)) (n : ℕ) :
    Function.Exact (differential D n) (differential D (n+1)) := by
  have e (k : ℕ) : Function.Bijective (compareRow D k) :=
    (hc k).comp (coefficientTensor A B M (k+1)).symm.bijective
  have hrow := GLCAmitsurAllDegrees.exact_row A B M (n+1)
  intro y
  constructor
  · intro hy
    obtain ⟨z, rfl⟩ := (e (n+1)).2 y
    rw [compareRow_differential, ← (compareRow D (n+2)).map_zero] at hy
    obtain ⟨x, hx⟩ := (hrow z).mp ((e (n+2)).1 hy)
    exact ⟨compareRow D n x, by rw [compareRow_differential, hx]⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := (e n).2 x
    rw [compareRow_differential, compareRow_differential,
      (hrow (GLCAmitsurAllDegrees.δ A B M (n+1) z)).mpr ⟨z,rfl⟩, map_zero]

/-- The front coface's relative base change, with the newly inserted B
factor read through the actual first tensor inclusion. -/
def frontStep (n : ℕ) : B ⊗[A] D.obj n →ₗ[A] D.obj (n+1) :=
  TensorProduct.lift
    { toFun := fun b => (D.action (n+1)
        (Algebra.TensorProduct.includeLeft (R := A) (S := A) b)).comp (D.face n 0)
      map_add' := fun b c => by
        ext x
        simp only [map_add, LinearMap.comp_apply, LinearMap.add_apply]
      map_smul' := fun a b => by
        ext x
        simp only [map_smul, LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply] }

theorem frontStep_tmul (n : ℕ) (b : B) (x : D.obj n) :
    frontStep D n (b ⊗ₜ[A] x) =
      D.action (n+1) (b ⊗ₜ[A] (1 : power A B (n+1))) (D.face n 0 x) := rfl

/-- Higher fixed-part comparisons are iterated relative base changes
of the vertex comparison. -/
theorem compare_succ (n : ℕ) :
    compare D (n+1) =
      (frontStep D n).comp (((compare D n).lTensor B).comp
        (TensorProduct.assoc A B (power A B (n+1)) M).toLinearMap) := by
  apply TensorProduct.ext'
  intro z x
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add p r hp hr => simp only [TensorProduct.add_tmul, map_add, hp, hr]
  | tmul b p =>
    change compare D (n+1) ((b ⊗ₜ[A] p) ⊗ₜ[A] x) =
      frontStep D n (b ⊗ₜ[A] compare D n (p ⊗ₜ[A] x))
    rw [compare_tmul, frontStep_tmul, compare_tmul, D.respects]
    change D.action (n+1) (b ⊗ₜ[A] p) (D.face n 0 (D.toFaces.fromFixed n x)) =
      D.action (n+1) (b ⊗ₜ[A] (1 : power A B (n+1)))
        (D.action (n+1) (insert A B (n+1) 0 p) (D.face n 0 (D.toFaces.fromFixed n x)))
    rw [insert_zero_apply]
    have hp : (b ⊗ₜ[A] (1 : power A B (n+1))) * ((1 : B) ⊗ₜ[A] p) =
        b ⊗ₜ[A] p := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [← hp, map_mul]
    rfl

/-- Only the vertex comparison and the front higher transitions need
to be checked bijective; the rest of the fixed-part comparisons follow. -/
theorem compare_bijective (h₀ : Function.Bijective (compare D 0))
    (hf : ∀ n, Function.Bijective (frontStep D n)) (n : ℕ) :
    Function.Bijective (compare D n) := by
  induction n with
  | zero => exact h₀
  | succ n ihn =>
    rw [compare_succ]
    exact (hf n).comp
      ((TensorProduct.congr (LinearEquiv.refl A B)
        (LinearEquiv.ofBijective (compare D n) ihn)).bijective.comp
          (TensorProduct.assoc A B (power A B (n+1)) M).bijective)

theorem exact_of_vertex_and_front [Module.FaithfullyFlat A B]
    (h₀ : Function.Bijective (compare D 0))
    (hf : ∀ n, Function.Bijective (frontStep D n)) (n : ℕ) :
    Function.Exact (differential D n) (differential D (n+1)) :=
  exact_differential D (compare_bijective D h₀ hf) n

end SemilinearFaces
end
end GLCAmitsurFixedPropagation
