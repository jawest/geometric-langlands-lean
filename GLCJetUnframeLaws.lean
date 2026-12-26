import GLCJetUnframeColumn
import GLCJetUnframeThree

/-! Transport of the diagonal and order cuts as equations of
isomorphisms, and of the cocycle on the restricted endpoint tensors. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Unframe
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 910000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 220000
open LocalChart ChartComparison Glue Law
attribute [local instance] Glue.pullModule

open Overlap (pair)
variable {k R A M : Type} [CommRing k] [CommRing R] [CommRing A] [Algebra k R]
  [Algebra k A] [Algebra R A] [IsScalarTower k R A] [AddCommGroup M] [Module R M]
  {m : Type} [Fintype m] [DecidableEq m]
  (e : A ⊗[R] M ≃ₗ[A] (m → A))
  {d : ℕ}
open Overlap (triple)

variable (E : JetIso k R M d)
local notation "PR" => AlgHom.toRingHom (right k R d)
local notation "q₀" => AlgHom.toRingHom (left k R d)
local notation "PA" => AlgHom.toRingHom (right k A d)
local notation "LA" => AlgHom.toRingHom (left k A d)

theorem columns (x : Pull PA (m → A)) :
    Curl.column LA m (localIso e E x) = (mat e E).mulVecLin (Curl.column PA m x) := by
  letI := (pair k R A d).toAlgebra
  exact restrict_apply (p := PR) (q := q₀) (a := PA) (b := LA)
    (Overlap.right k R A d) (Overlap.left k R A d) e E x

theorem local_normalized (h : Normalized E) : Normalized (localIso e E) := by
  unfold Normalized
  apply LinearEquiv.ext
  intro x
  apply (Curl.column (RingHom.id A) m).injective
  have t := column_extend (p := PA) (q := LA) (p' := RingHom.id A) (q' := RingHom.id A)
    (aug k A d).toRingHom (aug_right k A d) (aug_left k A d)
    (localIso e E) (mat e E) (columns e E) x
  rw [mat_norm e E h,Matrix.mulVecLin_apply,Matrix.one_mulVec] at t
  exact t

theorem local_reduce {n : ℕ} (h : n ≤ d) :
    reduceJet (localIso e E) h = localIso e (reduceJet E h) := by
  apply LinearEquiv.ext
  intro x
  apply (Curl.column (left k A n).toRingHom m).injective
  have t := column_extend (p := PA) (q := LA)
    (p' := (right k A n).toRingHom) (q' := (left k A n).toRingHom)
    (GraphShear.cut k A h) (fun _ => rfl) (fun _ => rfl)
    (localIso e E) (mat e E) (columns e E) x
  rw [mat_cut] at t
  exact t.trans (columns e (reduceJet E h) x).symm

theorem columns_face (i j : Fin 3) (x : Pull (pt k A d j) (m → A)) :
    Curl.column (pt k A d i) m (along (localIso e E) i j x) =
      ((GraphShear.face k A i j).mapMatrix (mat e E)).mulVecLin
        (Curl.column (pt k A d j) m x) :=
  column_extend (p := PA) (q := LA) (p' := pt k A d j) (q' := pt k A d i)
    (GraphShear.face k A i j) (face_right k A d i j) (face_left k A d i j)
    (localIso e E) (mat e E) (columns e E) x

theorem local_cocycle (h : Cocycle E) : Cocycle (localIso e E) := by
  unfold Cocycle
  apply LinearEquiv.ext
  intro x
  apply (Curl.column (pt k A d 0) m).injective
  have he := mat_cocycle e E h
  unfold GraphShear.cocycle at he
  rw [LinearEquiv.trans_apply,columns_face,columns_face,columns_face]
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,he]

end
end GLCJet.Unframe
