import GLCFirstJetsDiagonal
import Mathlib.Algebra.TrivSqZeroExt

open Algebra TensorProduct KaehlerDifferential
namespace GLCJet.Diagonal
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 250000

variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]

local notation "I" => KaehlerDifferential.ideal k A
local notation "J" => Parts k A
local notation "O" => Ω[A⁄k]
local notation "j" => cotangentInclusion k A
local notation "l" => left k A
local notation "a0" => augmentation k A

scoped instance cotangentRightModule : Module Aᵐᵒᵖ O := Module.compHom _ ((RingHom.id A).fromOpposite mul_comm)

theorem cotangent_left (a : A) (w : O) : j (a • w) = l a * j w := by
  rw [← IsScalarTower.algebraMap_smul (A ⊗[k] A) a w, map_smul]
  rfl

theorem cotangent_aug (w : O) : a0 (j w) = 0 := by
  have h : j w ∈ (I).cotangentIdeal := by
    exact ((I).cotangentEquivIdeal w).property
  exact RingHom.mem_ker.mp ((kernel_augmentation k A).symm ▸ h)

theorem cotangent_mul (w z : O) : j w * j z = 0 := by
  have h (x : O) : j x ∈ RingHom.ker (a0).toRingHom :=
    RingHom.mem_ker.mpr (cotangent_aug k A x)
  have e := Ideal.mul_mem_mul (h w) (h z)
  rw [← pow_two, augmentation_square_zero] at e
  exact Ideal.mem_bot.mp e

def splitHom : TrivSqZeroExt A O →+* J where
  toFun t := l t.fst + j t.snd
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, map_add]; abel
  map_mul' x y := by
    change l (x.fst * y.fst) + j (x.fst • y.snd + y.fst • x.snd) =
      (l x.fst + j x.snd) * (l y.fst + j y.snd)
    simp only [map_mul, map_add, cotangent_left]
    rw [add_mul, mul_add, mul_add, cotangent_mul, add_zero]
    rw [mul_comm (j x.snd)]
    abel

theorem splitHom_aug (t : TrivSqZeroExt A O) : a0 (splitHom k A t) = t.fst := by
  change a0 (l t.fst + j t.snd) = t.fst
  rw [map_add, augmentation_left, cotangent_aug, add_zero]

theorem splitHom_bijective : Function.Bijective (splitHom k A) := by
  constructor
  · intro t s e
    have ef := congrArg (a0 : J → A) e
    simp only [splitHom_aug] at ef
    change l t.fst + j t.snd = l s.fst + j s.snd at e
    rw [ef, add_right_inj] at e
    refine TrivSqZeroExt.ext ef ?_
    apply ((I).cotangentEquivIdeal).injective
    apply Subtype.ext
    exact e
  · intro x
    have h : x - l (a0 x) ∈ (I).cotangentIdeal := by
      rw [← kernel_augmentation]
      apply RingHom.mem_ker.mpr
      change a0 (x - l (a0 x)) = 0
      rw [map_sub, augmentation_left, sub_self]
    let w : O := ((I).cotangentEquivIdeal).symm ⟨x - l (a0 x), h⟩
    have hw : j w = x - l (a0 x) :=
      congrArg Subtype.val (((I).cotangentEquivIdeal).apply_symm_apply ⟨_, h⟩)
    refine ⟨⟨a0 x, w⟩, ?_⟩
    change l (a0 x) + j w = x
    rw [hw, add_sub_cancel]

def splitEquiv : TrivSqZeroExt A O ≃+* J where
  toEquiv := Equiv.ofBijective (splitHom k A) (splitHom_bijective k A)
  map_mul' := (splitHom k A).map_mul
  map_add' := (splitHom k A).map_add

theorem splitEquiv_left (x : A) : splitEquiv k A ⟨x, 0⟩ = l x := by
  change l x + j 0 = l x
  rw [map_zero, add_zero]

theorem splitEquiv_right (x : A) : splitEquiv k A ⟨x, D k A x⟩ = right k A x := by
  change l x + j (D k A x) = right k A x
  rw [← right_sub_left, add_sub_cancel]

end
end GLCJet.Diagonal
