import GLCJetTenSystem

/-! The two linear insertions are the summands of the ordinary tensor
connection. The product of the two infinitesimal increments is zero
in the actual first jet quotient. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Tower.Ten
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2600
set_option synthInstance.maxHeartbeats 230000
open LocalChart Glue Law Unframe
attribute [local instance] Glue.pullModule

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
  {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
open Reverse (pack pack_pure peel peel_gen peel_pack recover)
local notation "L" => AlgHom.toRingHom (left k R 1)
local notation "P" => AlgHom.toRingHom (right k R 1)
local notation "W" => Ω[R⁄k]

theorem join_add {B : Type} [CommRing B] (p : R →+* B)
    (x x' : Pull p M) (y : Pull p N) :
    join p (x+x') y = join p x y + join p x' y := by
  simp only [join,add_tmul,map_add]

theorem add_join {B : Type} [CommRing B] (p : R →+* B)
    (x : Pull p M) (y y' : Pull p N) :
    join p x (y+y') = join p x y + join p x y' := by
  simp only [join,tmul_add,map_add]

theorem nil (u : W ⊗[R] M) (v : W ⊗[R] N) :
    join L (pack k R M u) (pack k R N v) = 0 := by
  induction u using TensorProduct.induction_on with
  | zero => simp [join]
  | add _ _ a b => rw [map_add,join_add,a,b,zero_add]
  | tmul ω x =>
    induction v using TensorProduct.induction_on with
    | zero => simp [join]
    | add _ _ a b => rw [map_add,add_join,a,b,zero_add]
    | tmul η y =>
      rw [pack_pure,pack_pure,join_left,join_right,← mul_smul,
        Diagonal.cotangent_mul,zero_smul]

theorem pack_fst (u : W ⊗[R] M) (y : N) :
    join L (pack k R M u) (gen L y) =
      pack k R (M ⊗[R] N) ((((TensorProduct.mk R M N).flip y).lTensor W) u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp [join]
  | add _ _ a b => rw [map_add,join_add,a,b,map_add,map_add]
  | tmul ω x =>
    rw [pack_pure,join_left,join_gen,LinearMap.lTensor_tmul,pack_pure]
    rfl

theorem pack_snd (x : M) (v : W ⊗[R] N) :
    join L (gen L x) (pack k R N v) =
      pack k R (M ⊗[R] N) (((TensorProduct.mk R M N x).lTensor W) v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp [join]
  | add _ _ a b => rw [map_add,add_join,a,b,map_add,map_add]
  | tmul ω y =>
    rw [pack_pure,join_right,join_gen,LinearMap.lTensor_tmul,pack_pure]
    rfl

def Formula (C : M →+ (W ⊗[R] M)) (D : N →+ (W ⊗[R] N))
    (T : (M ⊗[R] N) →+ (W ⊗[R] (M ⊗[R] N))) : Prop :=
  ∀ x y, T (x ⊗ₜ[R] y) =
    ((TensorProduct.mk R M N).flip y).lTensor W (C x) +
      (TensorProduct.mk R M N x).lTensor W (D y)

theorem first (E : System k R M) (H : System k R N) :
    Formula (recover k R (E.iso 1)) (recover k R (H.iso 1))
      (recover k R ((tensor E H).iso 1)) := by
  intro x y
  change peel k R _ (pairIso E H 1 (gen P (x ⊗ₜ[R] y))) = _
  rw [pairIso,product_gen,Tower.expansion _ (E.normal 1),Tower.expansion _ (H.normal 1),
    join_add,add_join,add_join,join_gen,pack_snd,pack_fst,nil,add_zero,
    map_add,map_add,peel_gen,peel_pack,peel_pack,zero_add,add_comm]

end
end GLCJet.Tower.Ten
