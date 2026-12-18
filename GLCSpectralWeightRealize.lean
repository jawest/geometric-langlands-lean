import GLCSpectralWeightCoaction

/-! # Realizing every integer family by a genuine locally finite Laurent coaction -/

open CategoryTheory CategoryTheory.Limits
namespace GLCSpectral.Weight
noncomputable section
universe u v w r
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {C : Type v} [Category.{w} C] {I : Type r}
open scoped TensorProduct DirectSum
open LaurentPolynomial
variable {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

variable (X : Family k)

abbrev spread (i : ULift.{u} ℤ) := X i.down

abbrev total := dgSum (spread X)

abbrev put (i : ℤ) : X i ⟶ total X := dgIn (spread X) ⟨i⟩
abbrev get (i : ℤ) : total X ⟶ X i := dgOut (spread X) ⟨i⟩

theorem split_put (d i : ℤ) (x : (X d).V) :
    (put X i).val ((get X i).val ((put X d).val x)) =
      if d = i then (put X d).val x else 0 := by
  change enter (spread X) ⟨i⟩ (enter (spread X) ⟨d⟩ x ⟨i⟩) = _
  by_cases h : d = i
  · subst d
    rw [enter, DirectSum.lof_eq_of,DirectSum.lof_eq_of,DirectSum.of_eq_same,if_pos rfl]
    rfl
  · rw [if_neg h]
    have ne : (⟨d⟩ : ULift.{u} ℤ) ≠ ⟨i⟩ := fun he => h (congrArg ULift.down he)
    rw [enter,enter, DirectSum.lof_eq_of,DirectSum.lof_eq_of,DirectSum.of_eq_of_ne _ _ _ ne,map_zero]

theorem by_put {P : (total X).V → Prop} (x : (total X).V) (z : P 0)
    (a : ∀ x y, P x → P y → P (x+y)) (t : ∀ i y, P ((put X i).val y)) : P x := by
  change totalSum (spread X) at x
  induction x using DirectSum.induction_on with
  | zero => exact z
  | add x y hx hy => exact a x y hx hy
  | of i b => exact t i.down b

def tag : (total X).V →ₗ[k] (total X).V ⊗[k] L k :=
  DirectSum.toModule k _ _ (fun i => ((TensorProduct.mk k _ _).flip
    (T i.down : L k)).comp (put X i.down).val)

theorem tag_put (i : ℤ) (x : (X i).V) :
    tag X ((put X i).val x) = (put X i).val x ⊗ₜ[k] T i := by
  change tag X (enter (spread X) ⟨i⟩ x) = _
  rw [tag,enter,DirectSum.toModule_lof]
  rfl

theorem extract_tag (x : (total X).V) (i : ℤ) :
    extract k _ i (tag X x) = (put X i).val ((get X i).val x) := by
  induction x using by_put X with
  | z => simp
  | a _ _ p q => rw [map_add,map_add,p,q,map_add,map_add]
  | t d y => rw [tag_put,extract_T,split_put]

theorem tag_linear {A : DG k} (ρ : A.V →ₗ[k] A.V ⊗[k] L k)
    (f : (total X).V →ₗ[k] A.V)
    (h : ∀ d y, ρ (f ((put X d).val y)) = f ((put X d).val y) ⊗ₜ[k] T d)
    (x : (total X).V) : ρ (f x) = f.rTensor (L k) (tag X x) := by
  induction x using by_put X with
  | z => simp
  | a _ _ p q => rw [map_add,map_add,p,q,map_add,map_add]
  | t d y => rw [tag_put,LinearMap.rTensor_tmul,h]

def realize : Coacted k where
  base := total X
  ρ := tag X
  counit x := by
    induction x using by_put X with
    | z => simp
    | a _ _ p q => rw [map_add,map_add,p,q]
    | t d y => rw [tag_put,fold_T]
  assoc x := by
    induction x using by_put X with
    | z => simp
    | a _ _ p q => rw [map_add,map_add,p,q,map_add]
    | t d y => rw [tag_put,LinearMap.rTensor_tmul,tag_put,duplicate_T]
  graded j x hx i := by
    rw [extract_tag]
    exact (put X i).property.1 _ _ ((get X i).property.1 j _ hx)
  diff := tag_linear X (A := total X) _ _ (by
    intro d y
    rw [← (put X d).property.2.2,tag_put])
  act := tag_linear X (A := total X) _ _ (by
    intro d y
    rw [← (put X d).property.2.1,tag_put])

end
end GLCSpectral.Weight
