import GLCSpectralWeightEquivalence
import GLCSpectralWeightTests

/-! # Character twist multiplies the Laurent factor by the positive monomial -/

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

variable (X : Family k) (m : ℤ)

def translateIndex (m : ℤ) : ULift.{u} ℤ ≃ ULift.{u} ℤ where
  toFun i := ⟨i.down+m⟩
  invFun i := ⟨i.down-m⟩
  left_inv i := by simp
  right_inv i := by simp

def retag : (total X).V ≃ₗ[k] (total ((move m).obj X)).V :=
  DirectSum.lequivCongrLeft (M := fun i => (spread X i).V) k (translateIndex m)

theorem coordinate (x : (total X).V) (i : ℤ) :
    (get ((move m).obj X) i).val (retag X m x) = (get X (i-m)).val x := rfl

def forward : total X ⟶ total ((move m).obj X) :=
  ⟨(retag X m).toLinearMap,fun _ _ hx i => hx ((translateIndex m).symm i),
    fun _ => DirectSum.ext _ (fun _ => rfl), fun _ => DirectSum.ext _ (fun _ => rfl)⟩

theorem retag_put (i : ℤ) (y : (X (i-m)).V) :
    retag X m ((put X (i-m)).val y) = (put ((move m).obj X) i).val y := by
  apply DirectSum.ext
  rintro ⟨d⟩
  change enter (spread X) ⟨i-m⟩ y ⟨d-m⟩ =
    enter (spread ((move m).obj X)) ⟨i⟩ y ⟨d⟩
  rw [enter,enter,DirectSum.lof_eq_of,DirectSum.lof_eq_of]
  by_cases he : i = d
  · subst d
    rw [DirectSum.of_eq_same,DirectSum.of_eq_same]
  · have h : (⟨i⟩ : ULift.{u} ℤ) ≠ ⟨d⟩ := fun e => he (congrArg ULift.down e)
    have g : (⟨i-m⟩ : ULift.{u} ℤ) ≠ ⟨d-m⟩ :=
      fun e => he (sub_left_injective (congrArg ULift.down e))
    rw [DirectSum.of_eq_of_ne _ _ _ g,DirectSum.of_eq_of_ne _ _ _ h]

theorem character (x : (total X).V) :
    tag ((move m).obj X) (retag X m x) =
      TensorProduct.map (retag X m).toLinearMap (LinearMap.mul k (L k) (T m)) (tag X x) := by
  obtain ⟨y,rfl⟩ := (retag X m).symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  induction y using by_put ((move m).obj X) with
  | z => simp
  | a _ _ p q => rw [map_add,p,q,map_add,map_add,map_add]
  | t d y =>
    have e := (retag X m).symm_apply_eq.mpr (retag_put X m d y).symm
    rw [e,tag_put,tag_put,TensorProduct.map_tmul,LinearEquiv.coe_coe,retag_put]
    exact congrArg (fun z : L k => (put ((move m).obj X) d).val y ⊗ₜ[k] z) (by
      change T d = T m * T (d-m)
      rw [← T_add,show m+(d-m)=d by omega])

end
end GLCSpectral.Weight
