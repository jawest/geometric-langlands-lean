import GLCJetLawIdentity

/-! A concrete cover D(1) to run the descended construction without
assuming any output isomorphism or any comparison on jets. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Law
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1600
set_option synthInstance.maxHeartbeats 210000
open Glue
attribute [local instance] Glue.pullModule

open ChartComparison
variable (k R : Type) [CommRing k] [CommRing R] [Algebra k R]
  {m : Type} [Fintype m] [DecidableEq m]
  (C : (m → R) →+ (Ω[R⁄k] ⊗[R] (m → R)))

theorem self_form (z : Ω[R⁄k]) : KaehlerDifferential.map k k R R z = z := by
  have hz : z ∈ Submodule.span R (Set.range (D k R)) := by rw [span_range_derivation];trivial
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r,rfl⟩ := hx
    rw [map_D]
    rfl
  | zero => exact map_zero _
  | add x y hx hy ex ey => rw [map_add,ex,ey]
  | smul a x hx ex => rw [map_smul,ex]

omit [Fintype m] [DecidableEq m] in
theorem self_rule : Restricts C (TensorProduct.lid R (m → R)) C := by
  intro x
  rw [TensorProduct.lid_tmul,one_smul]
  generalize C x = z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul x y =>
    simp only [readForm,LinearEquiv.trans_apply,TensorProduct.congr_tmul,
      LinearEquiv.refl_apply,TensorProduct.lid_symm_apply,
      AlgebraTensorModule.cancelBaseChange_tmul,one_smul,forms,
      AlgebraTensorModule.rTensor_tmul,self_form]

abbrev singleSet (R : Type) [CommRing R] := ({1} : Set R)

theorem at_one (a : singleSet R) : IsLocalization.Away a.val R :=
  IsLocalization.away_of_isUnit_of_bijective R
    (by rw [show a.val = 1 from a.property]; exact isUnit_one) Function.bijective_id

def single (c : Chart k R) (hc : Leibniz k R (m → R) C) :
    Overlap.Frames C m (fun _ : singleSet R => R) where
  finite := Set.finite_singleton _
  spans := Ideal.span_singleton_one
  loc := at_one R
  chart := fun _ => c
  frame := fun _ => TensorProduct.lid R _
  conn := fun _ => C
  rule := fun _ => hc
  agrees := fun _ => self_rule k R C

theorem self_edges [Algebra ℚ R] (c : Chart k R) (hc : Leibniz k R (m → R) C)
    (i j : singleSet R) : Edge (single k R C c hc) i j := by
  letI : IsLocalization.Away (algebraMap R R j.val) R := at_one R j
  refine Edge.mk R (1 : (Matrix m m R)ˣ) ?_
  intro x
  change (1 : Matrix m m R).mulVecLin _ = _
  rw [Matrix.mulVecLin_apply,Matrix.one_mulVec]
  rfl

end
end GLCJet.Law
