import GLCJetUnframePair

/-! All three restrictions use the same chart frame at a shared vertex.
The middle changes of basis cancel in the ordered product. -/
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

def along (i j : Fin 3) :
    Pull (pt k R d j) M ≃ₗ[TripleChart.Jets k R d] Pull (pt k R d i) M :=
  extend (GraphShear.face k R i j) (p := PR) (q := q₀)
    (p' := pt k R d j) (q' := pt k R d i)
    (face_right k R d i j) (face_left k R d i j) E

def Cocycle : Prop := (along E 1 2).trans (along E 0 1) = along E 0 2

theorem mat_face (i j : Fin 3) :
    letI := (triple k R A d).toAlgebra
    (GraphShear.face k A i j).mapMatrix (mat e E) =
      record (p := pt k R d j) (q := pt k R d i) (a := pt k A d j) (b := pt k A d i)
        (pt_map k d j) (pt_map k d i) e (along E i j) := by
  letI := (pair k R A d).toAlgebra
  letI := (triple k R A d).toAlgebra
  exact (record_extend (p := PR) (q := q₀) (a := PA) (b := LA)
    (p' := pt k R d j) (q' := pt k R d i) (a' := pt k A d j) (b' := pt k A d i)
    (Overlap.right k R A d) (Overlap.left k R A d) e E
    (GraphShear.face k R i j) (face_right k R d i j) (face_left k R d i j)
    (GraphShear.face k A i j) (RingHom.congr_fun (Overlap.face k R A d i j))
    (pt_map k d j) (pt_map k d i) (face_right k A d i j) (face_left k A d i j)).symm

theorem mat_cocycle (h : Cocycle E) : GraphShear.cocycle k A (mat e E) := by
  letI := (triple k R A d).toAlgebra
  unfold GraphShear.cocycle
  unfold Cocycle at h
  rw [mat_face,mat_face,mat_face,← record_trans,h]

end
end GLCJet.Unframe
