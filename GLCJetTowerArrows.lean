import GLCJetTowerEquiv

/-! Changing the cover does not affect the rebuilt tower. Horizontal
morphisms correspond to intertwiners by the identity on linear maps. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Tower
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 220000
open LocalChart ChartComparison Glue Law
attribute [local instance] Glue.pullModule

open Unframe
variable {k R M : Type} [CommRing k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
variable {m : Type} [Fintype m] [DecidableEq m]
  {s : Set R} {A : s → Type} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
  [∀ i, Algebra R (A i)] [∀ i, IsScalarTower k R (A i)] [∀ i, Algebra ℚ (A i)]
variable (F : Cover k R M m s A)

theorem build_independent {n : Type} [Fintype n] [DecidableEq n]
    {t : Set R} {B : t → Type} [∀ j, CommRing (B j)] [∀ j, Algebra k (B j)]
    [∀ j, Algebra R (B j)] [∀ j, IsScalarTower k R (B j)] [∀ j, Algebra ℚ (B j)]
    (G : Cover k R M n t B) (C : FlatOp k R M) :
    build F C = build G C := by
  apply extract_injective F
  rw [extract_build]
  apply flat_ext
  exact (congrArg FlatOp.op (extract_build G C)).symm

variable {N : Type} [AddCommGroup N] [Module R N] {n : Type} [Fintype n] [DecidableEq n]
  (G : Cover k R N n s A) (C : FlatOp k R M) (D : FlatOp k R N)
  (E : System k R M) (H : System k R N) (f : M →ₗ[R] N)

def Square (d : ℕ) : Prop :=
  ∀ x : Pull (right k R d).toRingHom M,
    Reverse.liftMap (left k R d).toRingHom f (E.iso d x) =
      H.iso d (Reverse.liftMap (right k R d).toRingHom f x)

theorem build_horizontal :
    Horizontal C.op D.op f ↔ ∀ d, Square (build F C) (build G D) f d :=
  Reverse.horizontal_iff (charts F C) C.rule C.flat (edges (charts F C))
    (charts G D) D.rule D.flat (edges (charts G D)) f

theorem extract_horizontal :
    Horizontal (extract F E).op (extract G H).op f ↔ ∀ d, Square E H f d := by
  rw [build_horizontal F G,build_extract,build_extract]

include F G in
theorem all_iff_one :
    (∀ d, Square E H f d) ↔ Square E H f 1 := by
  have h : Square (build F (extract F E)) (build G (extract G H)) f 1 ↔
      Horizontal (extract F E).op (extract G H).op f :=
    Reverse.first_iff (charts F (extract F E)) (extract F E).rule (extract F E).flat (edges (charts F (extract F E)))
      (charts G (extract G H)) (extract G H).rule (extract G H).flat (edges (charts G (extract G H))) f
  rw [build_extract,build_extract,extract_horizontal] at h
  exact h.symm

def arrows :
    {g : M →ₗ[R] N // Horizontal (extract F E).op (extract G H).op g} ≃
      {g : M →ₗ[R] N // ∀ d, Square E H g d} where
  toFun g := ⟨g.val,(extract_horizontal F G E H g.val).mp g.property⟩
  invFun g := ⟨g.val,(extract_horizontal F G E H g.val).mpr g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end
end GLCJet.Tower
