import GLCJetOverlapNatural

/-! Per-edge compatibility on a finite principal cover with prescribed free frames. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Overlap
open ChartComparison
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 1550
set_option synthInstance.maxHeartbeats 210000

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
  {M : Type} [AddCommGroup M] [Module R M] {m : Type} [Fintype m] [DecidableEq m]
  {s : Set R} {A : s → Type} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
  [∀ i, Algebra R (A i)] [∀ i, IsScalarTower k R (A i)] [∀ i, Algebra ℚ (A i)]
  {C : M →+ (Ω[R⁄k] ⊗[R] M)}

/-- Actual local restrictions, specified on the images of module generators.
No local flatness or jet-compatibility field is supplied. -/
structure Frames (C : M →+ (Ω[R⁄k] ⊗[R] M)) (m : Type) {s : Set R}
    (A : s → Type) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    [∀ i, Algebra R (A i)] [∀ i, IsScalarTower k R (A i)] where
  finite : Finite s
  spans : Ideal.span s = ⊤
  loc : ∀ i, IsLocalization.Away i.val (A i)
  chart : ∀ i, Chart k (A i)
  frame : ∀ i, (A i ⊗[R] M) ≃ₗ[A i] (m → A i)
  conn : ∀ i, (m → A i) →+ (Ω[A i⁄k] ⊗[A i] (m → A i))
  rule : ∀ i, Leibniz k (A i) (m → A i) (conn i)
  agrees : ∀ i, Restricts C (frame i) (conn i)

variable (F : Frames C m A) (i j : s)
variable (S : Type) [CommRing S] [Algebra k S] [Algebra R S]
  [Algebra (A i) S] [Algebra (A j) S] [IsScalarTower k R S]
  [IsScalarTower k (A i) S] [IsScalarTower k (A j) S]
  [IsScalarTower R (A i) S] [IsScalarTower R (A j) S]
  [IsLocalization.Away (algebraMap R (A i) j.val) S]

include F in
omit [Fintype m] [DecidableEq m] [∀ i, Algebra ℚ (A i)] [Algebra k S] [IsScalarTower k R S]
  [IsScalarTower k (A i) S] [IsScalarTower k (A j) S] in
theorem double_open :
    IsLocalization.Away (i.val * j.val) S ∧
    IsLocalization.Away (algebraMap R (A j) i.val) S := by
  letI := F.loc i
  letI := F.loc j
  exact ⟨IsLocalization.Away.mul' (A i) S i.val j.val,
    IsLocalization.Away.commutes (A j) (A i) S j.val i.val⟩

/-- Chart j transport on the overlap is chart i transport conjugated by
the two different endpoint images of the transition from i to j. -/
theorem compatible [Algebra ℚ S] (hc : Leibniz k R M C) (fc : GLCCurveFlat.Flat C hc)
    (G : (Matrix m m S)ˣ)
    (agree : ∀ x, G.val.mulVecLin (coords R (A i) S (F.frame i) x) =
      coords R (A j) S (F.frame j) x) (d : ℕ) :
    restrict k (A j) S (F.conn j) (F.chart j) d =
      G.val.map (LocalChart.left k S d) * restrict k (A i) S (F.conn i) (F.chart i) d *
      G.inv.map (LocalChart.right k S d) := by
  have h := compare k (A i) S R (A j) C hc fc (F.frame i) (F.frame j)
    (F.conn i) (F.conn j) (F.rule i) (F.rule j) (F.agrees i) (F.agrees j)
    G.val agree (F.chart i) (F.chart j) (algebraMap R (A i) j.val) d
  rw [← h,Matrix.mul_assoc]
  have p : G.val.map (LocalChart.right k S d) * G.inv.map (LocalChart.right k S d) = 1 := by
    let f := (LocalChart.right k S d).toRingHom
    change f.mapMatrix G.val * f.mapMatrix G.inv = 1
    rw [← map_mul,G.val_inv,map_one]
  rw [p,Matrix.mul_one]

end
end GLCJet.Overlap
