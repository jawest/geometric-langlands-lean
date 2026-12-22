import GLCAmitsurCodegeneracy
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-! The finite tensor powers represent tuples of maps from the cover.
A function on slots gives an algebra map by that universal property. -/
open scoped TensorProduct
namespace GLCAmitsurPowerMaps
open GLCAmitsurCofaceAlgebra
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- Insert a cover element in one indicated coordinate, with units elsewhere. -/
def slot : (n : ℕ) → Fin n → B →ₐ[A] power A B n
  | 0, i => Fin.elim0 i
  | n+1, i => Fin.cases Algebra.TensorProduct.includeLeft
      (fun j => Algebra.TensorProduct.includeRight.comp (slot n j)) i

theorem slot_zero (n : ℕ) (b : B) :
    slot A B (n+1) 0 b = b ⊗ₜ[A] (1 : power A B n) := rfl

theorem slot_succ (n : ℕ) (i : Fin n) (b : B) :
    slot A B (n+1) i.succ b = (1 : B) ⊗ₜ[A] slot A B n i b := rfl

variable {A B}

/-- Maps out of a tensor power are determined by their singleton slots. -/
theorem slot_ext {R : Type u} [CommRing R] [Algebra A R] (n : ℕ)
    {f g : power A B n →ₐ[A] R}
    (h : ∀ i : Fin n, ∀ b, f (slot A B n i b) = g (slot A B n i b)) : f=g := by
  induction n with
  | zero =>
    apply DFunLike.ext
    intro x
    change f ((algebraMap A (power A B 0)) (show A from x)) =
      g ((algebraMap A (power A B 0)) (show A from x))
    rw [AlgHom.commutes, AlgHom.commutes]
  | succ n ih =>
    let l : power A B n →ₐ[A] power A B (n+1) := Algebra.TensorProduct.includeRight
    have hright : f.comp l = g.comp l := by
      apply ih
      intro i b
      exact h i.succ b
    apply AlgHom.toLinearMap_injective
    apply TensorProduct.ext'
    intro b x
    change f (b ⊗ₜ[A] x) = g (b ⊗ₜ[A] x)
    have ht : (b ⊗ₜ[A] x : power A B (n+1)) = slot A B (n+1) 0 b * l x := by
      rw [slot_zero]
      change _ = (b ⊗ₜ[A] (1 : power A B n)) * ((1 : B) ⊗ₜ[A] x)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [ht, map_mul, map_mul, h 0 b]
    exact congrArg (g (slot A B (n+1) 0 b) * ·) (DFunLike.congr_fun hright x)

variable (A B)

/-- Transport along an arbitrary map of slots, multiplying elements
that land in the same slot. -/
def mapSlots (m : ℕ) : (n : ℕ) → (Fin n → Fin m) → power A B n →ₐ[A] power A B m
  | 0, _ => Algebra.ofId A _
  | n+1, f => Algebra.TensorProduct.lift (slot A B m (f 0))
    (mapSlots m n (fun i => f i.succ)) (fun _ _ => Commute.all _ _)

theorem mapSlots_tmul (n m : ℕ) (f : Fin (n+1) → Fin m)
    (b : B) (x : power A B n) :
    mapSlots A B m (n+1) f (b ⊗ₜ[A] x) =
      slot A B m (f 0) b * mapSlots A B m n (fun i => f i.succ) x := rfl

theorem mapSlots_slot (n m : ℕ) (f : Fin n → Fin m) (i : Fin n) (b : B) :
    mapSlots A B m n f (slot A B n i b) = slot A B m (f i) b := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [slot_zero, mapSlots_tmul, map_one, mul_one]
    · rw [slot_succ, mapSlots_tmul, map_one, one_mul, ih]

theorem mapSlots_id (n : ℕ) :
    mapSlots A B n n id = AlgHom.id A _ := by
  apply slot_ext
  intro i b
  rw [mapSlots_slot]
  rfl

theorem mapSlots_comp (n m k : ℕ) (f : Fin n → Fin m) (g : Fin m → Fin k) :
    (mapSlots A B k m g).comp (mapSlots A B m n f) = mapSlots A B k n (g ∘ f) := by
  apply slot_ext
  intro i b
  change mapSlots A B k m g (mapSlots A B m n f (slot A B n i b)) = _
  rw [mapSlots_slot, mapSlots_slot, mapSlots_slot]
  rfl

theorem face_slot (n : ℕ) (i : Fin (n+1)) (j : Fin n) (b : B) :
    face A B n i (slot A B n j b) = slot A B (n+1) (i.succAbove j) b := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · change insert A B (n+1) 0 (slot A B (n+1) j b) = _
      rw [insert_zero_apply, Fin.zero_succAbove, slot_succ]
    · refine Fin.cases ?_ (fun j => ?_) j
      · rw [Fin.succ_succAbove_zero, slot_zero, slot_zero]
        change insert A B (n+1) (i.val+1) (b ⊗ₜ[A] (1 : power A B n)) = _
        rw [insert_succ_tmul, map_one]
      · rw [Fin.succ_succAbove_succ, slot_succ, slot_succ]
        change insert A B (n+1) (i.val+1) ((1 : B) ⊗ₜ[A] slot A B n j b) = _
        rw [insert_succ_tmul]
        exact congrArg (fun y => (1 : B) ⊗ₜ[A] y) (ih i j)

theorem merge_slot (n : ℕ) (i : Fin (n+1)) (j : Fin (n+2)) (b : B) :
    GLCAmitsurCodegeneracy.degeneracy A B n i (slot A B (n+2) j b) =
      slot A B (n+1) (i.predAbove j) b := by
  have head (n : ℕ) (j : Fin (n+2)) :
      GLCAmitsurCodegeneracy.degeneracy A B n 0 (slot A B (n+2) j b) =
        slot A B (n+1) ((0 : Fin (n+1)).predAbove j) b := by
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [Fin.predAbove_right_zero]
      change GLCAmitsurCodegeneracy.merge A B n 0 (slot A B (n+2) 0 b) = _
      rw [GLCAmitsurCodegeneracy.merge_zero, slot_zero, slot_zero]
      change GLCAmitsurCodegeneracy.mergeFront A B n
        (b ⊗ₜ[A] ((1 : B) ⊗ₜ[A] (1 : power A B n))) = _
      rw [GLCAmitsurCodegeneracy.mergeFront_tmul, mul_one]
    · rw [Fin.predAbove_zero_succ]
      change GLCAmitsurCodegeneracy.merge A B n 0 (slot A B (n+2) j.succ b) = _
      rw [GLCAmitsurCodegeneracy.merge_zero, slot_succ]
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [slot_zero, GLCAmitsurCodegeneracy.mergeFront_tmul, one_mul]
      · rw [slot_succ, GLCAmitsurCodegeneracy.mergeFront_tmul, one_mul]
  induction n with
  | zero =>
    have h : i=0 := by apply Fin.ext; have := i.isLt; omega
    subst i
    exact head 0 j
  | succ n ih =>
    refine Fin.cases (head (n+1) j) (fun i => ?_) i
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [Fin.predAbove_right_zero, slot_zero, slot_zero]
      change GLCAmitsurCodegeneracy.merge A B (n+1) (i.val+1)
        (b ⊗ₜ[A] (1 : power A B (n+2))) = _
      rw [GLCAmitsurCodegeneracy.merge_succ_tmul, map_one]
    · rw [Fin.succ_predAbove_succ, slot_succ, slot_succ]
      change GLCAmitsurCodegeneracy.merge A B (n+1) (i.val+1)
        ((1 : B) ⊗ₜ[A] slot A B (n+2) j b) = _
      rw [GLCAmitsurCodegeneracy.merge_succ_tmul]
      exact congrArg (fun y => (1 : B) ⊗ₜ[A] y) (ih i j)

theorem mapSlots_face (n : ℕ) (i : Fin (n+1)) :
    mapSlots A B (n+1) n i.succAbove = face A B n i := by
  apply slot_ext
  intro j b
  rw [mapSlots_slot, face_slot]

theorem mapSlots_merge (n : ℕ) (i : Fin (n+1)) :
    mapSlots A B (n+1) (n+2) i.predAbove = GLCAmitsurCodegeneracy.degeneracy A B n i := by
  apply slot_ext
  intro j b
  rw [mapSlots_slot, merge_slot]

open CategoryTheory

/-- The bundled A-algebras used for these positive stages. -/
instance stageCategory : Category (Stage A) where
  Hom S T := S →ₐ[A] T
  id S := AlgHom.id A S
  comp f g := g.comp f
  id_comp _ := AlgHom.comp_id _
  comp_id _ := AlgHom.id_comp _
  assoc _ _ _ := (AlgHom.comp_assoc _ _ _).symm

/-- The full ordinary cosimplicial algebra of positive Amitsur powers,
constructed on arbitrary simplex morphisms. -/
def cosimplicial : SimplexCategory ⥤ Stage A where
  obj Δ := power A B (Δ.len+1)
  map {Δ Θ} f := mapSlots A B (Θ.len+1) (Δ.len+1) f.toOrderHom
  map_id Δ := mapSlots_id A B (Δ.len+1)
  map_comp {Δ Θ Ω} f g := (mapSlots_comp A B (Δ.len+1) (Θ.len+1) (Ω.len+1)
    f.toOrderHom g.toOrderHom).symm

theorem cosimplicial_face (n : ℕ) (i : Fin (n+2)) :
    (cosimplicial A B).map (SimplexCategory.δ i) = face A B (n+1) i :=
  mapSlots_face A B (n+1) i

theorem cosimplicial_degeneracy (n : ℕ) (i : Fin (n+1)) :
    (cosimplicial A B).map (SimplexCategory.σ i) = GLCAmitsurCodegeneracy.degeneracy A B n i :=
  mapSlots_merge A B n i

end
end GLCAmitsurPowerMaps
