import GLCJetReverseRead
import GLCJetReverseMaps

/-! A first-order commuting square detects horizontality. It therefore
detects every finite commuting square. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Reverse
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 3200
set_option synthInstance.maxHeartbeats 210000
open LocalChart ChartComparison Glue Law
attribute [local instance] Glue.pullModule
open Overlap (pair Frames coords)

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
  {M : Type} [AddCommGroup M] [Module R M] {m : Type} [Fintype m] [DecidableEq m]
  {s : Set R} {A : s → Type} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
  [∀ i, Algebra R (A i)] [∀ i, IsScalarTower k R (A i)] [∀ i, Algebra ℚ (A i)]
  {C : M →+ (Ω[R⁄k] ⊗[R] M)}
variable {N : Type} [AddCommGroup N] [Module R N] {n : Type} [Fintype n] [DecidableEq n]
  {H : N →+ (Ω[R⁄k] ⊗[R] N)}
variable (F : Frames C m A) (hc : Leibniz k R M C) (fc : GLCCurveFlat.Flat C hc)
  (u : ∀ i j : s, Edge F i j) (G : Frames H n A) (hh : Leibniz k R N H)
  (fh : GLCCurveFlat.Flat H hh) (v : ∀ i j : s, Edge G i j) (f : M →ₗ[R] N)
local notation "J" => Jets k R
local notation "L" => LocalChart.left k R
local notation "P" => LocalChart.right k R

theorem expansion (x : M) :
    transport F hc fc u 1 (gen (P 1).toRingHom x) =
      gen (L 1).toRingHom x + pack k R M (C x) := by
  letI alg (i : s) : Algebra (J 1) (Jets k (A i) 1) := (pair k R (A i) 1).toAlgebra
  letI loc (i : s) : IsLocalization.Away (L 1 i.val) (Jets k (A i) 1) := by
    letI := F.loc i
    exact local_pair k R 1 (A i) i.val
  have hl (i : s) : IsLocalizedModule (.powers (L 1 i.val)) (localLeft F 1 i) :=
    read_local (L 1).toRingHom (left k (A i) 1).toRingHom
      (Overlap.left k R (A i) 1) (F.frame i) _
  apply detect F.spans (L 1).toRingHom (localLeft F 1) hl
  intro i
  funext b
  rw [restriction,map_add,Pi.add_apply,pack_entry,matrix_one F hc fc,Overlap.project,
    ← F.agrees i x,LinearEquiv.symm_apply_apply,self_form]
  unfold localLeft localRight
  rw [read_gen,read_gen]
  exact first_vector k (A i) (F.conn i) (F.rule i) (F.frame i (1 ⊗ₜ[R] x)) b

theorem round_trip : recover k R (transport F hc fc u 1) = C := by
  apply AddMonoidHom.ext
  intro x
  change peel k R M (transport F hc fc u 1 (gen (P 1).toRingHom x)) = C x
  rw [expansion,map_add,peel_gen,peel_pack,zero_add]

theorem peel_natural (k : Type) [CommRing k] [Algebra k R]
    (z : Pull (LocalChart.left k R 1).toRingHom M) :
    peel k R N (liftMap (LocalChart.left k R 1).toRingHom f z) =
      f.lTensor (Ω[R⁄k]) (peel k R M z) := by
  induction z using pull_induct (LocalChart.left k R 1).toRingHom with
  | hz => simp
  | ha x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | hg b x => rw [map_smul,lift_gen,peel_pure,peel_pure,LinearMap.lTensor_tmul]

theorem of_first (h : intertwines F hc fc u G hh fh v f 1) : Horizontal C H f := by
  intro x
  have eq := congrArg (peel k R N) (h (gen (P 1).toRingHom x))
  rw [peel_natural f k,lift_gen] at eq
  change f.lTensor (Ω[R⁄k]) (recover k R (transport F hc fc u 1) x) =
    recover k R (transport G hh fh v 1) (f x) at eq
  rwa [round_trip,round_trip,eq_comm] at eq

theorem horizontal_iff :
    Horizontal C H f ↔ ∀ d, intertwines F hc fc u G hh fh v f d :=
  ⟨all_orders F hc fc u G hh fh v f,fun h => of_first F hc fc u G hh fh v f (h 1)⟩

theorem first_iff :
    intertwines F hc fc u G hh fh v f 1 ↔ Horizontal C H f :=
  ⟨of_first F hc fc u G hh fh v f,fun h => all_orders F hc fc u G hh fh v f h 1⟩

end
end GLCJet.Reverse
