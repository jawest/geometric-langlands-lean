import GLCAmitsurBarRetract

/-! Insert a fresh initial slot. Removing it via the algebra retraction is
natural under all operators on the old slots. -/
open CategoryTheory Simplicial TensorProduct
open scoped TensorProduct
namespace GLCAmitsurBarPrism
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurBarCycles
  GLCAmitsurBarScalar GLCAmitsurBarRetract GLCAmitsurNaturalityTriple
  GLCAmitsurCofaceAlgebra GLCAmitsurPowerMaps GLCAmitsurCanonicalDiagram
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {i j k l : SimplexCategory}

def T (i : SimplexCategory) := ⦋i.len+1⦌

def shift (a : i ⟶ j) : T i ⟶ T j :=
  SimplexCategory.Hom.mk ⟨Fin.cases 0 (fun p => (a.toOrderHom p).succ), by
    intro p q
    refine Fin.cases ?_ (fun x => ?_) p
    · intro _; exact Fin.zero_le _
    · refine Fin.cases ?_ (fun y => ?_) q
      · intro h; exact False.elim ((not_le.mpr (Fin.succ_pos x)) h)
      · intro h
        exact Fin.succ_le_succ_iff.mpr (a.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h))⟩

def tail (i : SimplexCategory) : i ⟶ T i :=
  SimplexCategory.Hom.mk ⟨Fin.succ, fun _ _ h => Fin.succ_le_succ_iff.mpr h⟩

def head (i : SimplexCategory) : ⦋0⦌ ⟶ T i := SimplexCategory.const _ _ 0

theorem shift_comp (a : i ⟶ j) (b : j ⟶ k) :
    shift (a ≫ b) = shift a ≫ shift b := by
  apply SimplexCategory.Hom.ext
  ext p
  refine Fin.cases ?_ (fun _ => ?_) p <;> rfl

theorem shift_id (i : SimplexCategory) : shift (𝟙 i) = 𝟙 (T i) := by
  apply SimplexCategory.Hom.ext
  ext p
  refine Fin.cases ?_ (fun _ => ?_) p <;> rfl

theorem head_shift (a : i ⟶ j) : head i ≫ shift a = head j := rfl

theorem tail_shift (a : i ⟶ j) : tail i ≫ shift a = a ≫ tail j := rfl

variable (e : B →ₐ[A] A)
abbrev Pow (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] (i : SimplexCategory) :=
  (power A B (i.len+1)).carrier

def drop (e : B →ₐ[A] A) (i : SimplexCategory) : Pow A B (T i) →ₐ[A] Pow A B i :=
  Algebra.TensorProduct.lift ((Algebra.ofId A _).comp e) (AlgHom.id A _)
    (fun _ _ => Commute.all _ _)

theorem drop_zero (i : SimplexCategory) (x : B) :
    drop e i (slot A B ((T i).len+1) 0 x) = algebraMap A (Pow A B i) (e x) := by
  change algebraMap A (Pow A B i) (e x) * 1 = _
  rw [mul_one]

theorem drop_succ (i : SimplexCategory) (p : Fin (i.len+1)) (x : B) :
    drop e i (slot A B ((T i).len+1) p.succ x) = slot A B (i.len+1) p x := by
  change algebraMap A (Pow A B i) (e 1) * slot A B (i.len+1) p x = _
  rw [map_one,map_one,one_mul]

theorem drop_tail (i : SimplexCategory) (r : Pow A B i) :
    drop e i (changeOf A B (tail i) r) = r := by
  have h : (drop e i).comp (changeOf A B (tail i)) = AlgHom.id A _ := by
    apply slot_ext
    intro p x
    rw [AlgHom.comp_apply, changeOf, mapSlots_slot]
    exact drop_succ e i p x
  exact DFunLike.congr_fun h r

theorem drop_shift (a : i ⟶ j) (r : Pow A B (T i)) :
    drop e j (changeOf A B (shift a) r) = changeOf A B a (drop e i r) := by
  have h : (drop e j).comp (changeOf A B (shift a)) = (changeOf A B a).comp (drop e i) := by
    apply slot_ext
    intro p x
    rw [AlgHom.comp_apply, AlgHom.comp_apply]
    unfold changeOf
    rw [mapSlots_slot]
    refine Fin.cases ?_ (fun q => ?_) p
    · rw [drop_zero, AlgHom.commutes]
      exact drop_zero e j x
    · rw [drop_succ, mapSlots_slot]
      exact drop_succ e j (a.toOrderHom q) x
  exact DFunLike.congr_fun h r

end
end GLCAmitsurBarPrism
