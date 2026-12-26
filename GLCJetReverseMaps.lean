import GLCJetReverseTensor
import GLCJetLawDetect

/-! An ordinary module map in the two chosen frames and its endpoint
extensions. The source and target ranks may differ. -/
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

def framed (i : s) : Matrix n m (A i) :=
  LinearMap.toMatrix' ((G.frame i).toLinearMap.comp
    ((f.baseChange (A i)).comp (F.frame i).symm.toLinearMap))

omit [Fintype n] [DecidableEq n] [∀ i, Algebra ℚ (A i)] in
theorem agrees (i : s) :
    Agrees f (F.frame i) (G.frame i) (framed F G f i).mulVecLin := by
  unfold framed
  rw [← Matrix.toLin'_apply',Matrix.toLin'_toMatrix']
  intro z
  simp

omit [Fintype n] [DecidableEq n] [∀ i, Algebra ℚ (A i)] in
theorem on_open (h : Horizontal C H f) (i : s) :
    Horizontal (F.conn i) (G.conn i) (framed F G f i).mulVecLin := by
  apply horizontal_of_generators (F.frame i) _ _ _ (F.rule i) (G.rule i)
  intro x
  apply (readForm k (G.frame i)).injective
  rw [read_defect C H f (F.frame i) (G.frame i) (F.conn i) (G.conn i) _
    (F.agrees i) (G.agrees i) (agrees F G f i), (horizontal_iff_zero _ _ _).mp h,map_zero,map_zero]

omit [∀ i, Algebra ℚ (A i)] in
theorem read_map {B W : Type} [CommRing B] [CommRing W] [Algebra B W]
    (i : s) (p : R →+* B) (q : A i →+* W) (sq : ∀ r, algebraMap B W (p r) = q (algebraMap R (A i) r))
    (x : Pull p M) :
    Glue.read p q sq (G.frame i) (liftMap p f x) =
      ((framed F G f i).map q).mulVecLin (Glue.read p q sq (F.frame i) x) := by
  induction x using generate p with
  | hz => simp
  | ha x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | hs c x hx =>
    rw [map_smul,map_smul,hx,map_smul,← IsScalarTower.algebraMap_smul W c,
      ← IsScalarTower.algebraMap_smul W c,map_smul]
  | hg x =>
    rw [lift_gen,read_gen,read_gen]
    have a := agrees F G f i (1 ⊗ₜ[R] x)
    rw [LinearMap.baseChange_tmul] at a
    rw [← a]
    exact funext (q.map_mulVec _ _)

def intertwines (d : ℕ) : Prop :=
  ∀ x : Pull (P d).toRingHom M,
    liftMap (L d).toRingHom f (transport F hc fc u d x) =
      transport G hh fh v d (liftMap (P d).toRingHom f x)

theorem all_orders (h : Horizontal C H f) (d : ℕ) :
    intertwines F hc fc u G hh fh v f d := by
  letI alg (i : s) : Algebra (J d) (Jets k (A i) d) := (pair k R (A i) d).toAlgebra
  letI loc (i : s) : IsLocalization.Away (L d i.val) (Jets k (A i) d) := by
    letI := F.loc i
    exact local_pair k R d (A i) i.val
  have hl (i : s) : IsLocalizedModule (.powers (L d i.val)) (localLeft G d i) :=
    read_local (L d).toRingHom (left k (A i) d).toRingHom
      (Overlap.left k R (A i) d) (G.frame i) _
  intro x
  apply detect F.spans (L d).toRingHom (localLeft G d) hl
  intro i
  have nat := FrameNatural.natural k (A i) (F.conn i) (G.conn i) (F.rule i) (G.rule i)
    (Overlap.restriction_flat k R (A i) (F.frame i) C (F.conn i) hc (F.rule i) (F.agrees i) fc)
    (Overlap.restriction_flat k R (A i) (G.frame i) H (G.conn i) hh (G.rule i) (G.agrees i) fh)
    (framed F G f i) (on_open F G f h i) (F.chart i) (G.chart i) d
  have le (z : Pull (L d).toRingHom M) : localLeft G d i (liftMap (L d).toRingHom f z) =
      ((framed F G f i).map (left k (A i) d)).mulVecLin (localLeft F d i z) :=
    read_map F G f i (L d).toRingHom (left k (A i) d).toRingHom (Overlap.left k R (A i) d) z
  have re (z : Pull (P d).toRingHom M) : localRight G d i (liftMap (P d).toRingHom f z) =
      ((framed F G f i).map (right k (A i) d)).mulVecLin (localRight F d i z) :=
    read_map F G f i (P d).toRingHom (right k (A i) d).toRingHom (Overlap.right k R (A i) d) z
  rw [le,restriction,restriction,re]
  simp only [matrix,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,nat]

end
end GLCJet.Reverse
