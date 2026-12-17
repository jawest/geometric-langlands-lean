import GLCAffineCartierOnCharts

/-! Transport the global operator back to each actual module sheaf.
Its pairing represents tensor by the signed line. Test a sheaf map on
all opens by the signed horizontal equation, without choosing a lift. -/

open CategoryTheory AlgebraicGeometry Opposite
open GLC1.ProjectiveLine.TwoChart (model)
namespace GLCAffineCartier.ChartAffine
open Recovery Geometry Regular Forms Descent TwoChart
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]
  (A B : FlatSheaf k p)
local notation "E" => flatEquivalence k p
local notation "Z" => model k

def charts : Connections k p := (E).inverse.obj A

def frame : A.carrier ≅ sheaf (forgetPair (charts A)) :=
  (forgetFlat k p).mapIso ((E).counitIso.app A).symm

theorem frame_realizes : Realizes A.zero A.infinity (charts A) (frame A) :=
  ((E).counitIso.inv.app A).property

def operator : OperatorSheaf (model k) := recoveredOperator (P := charts A) (frame A)

def product : Bilinear (Signed.canonical k) A.carrier (operator A).target :=
  recoveredPairing (P := charts A) (frame A)

theorem product_tensor : IsTensor (product A) :=
  recovered_tensor (P := charts A) (frame A)

theorem product_leibniz (U : (Z).Opens) (a : Γ(Z, U)) (x : Sec A.carrier U) :
    (operator A).op U (a • x) =
      (product A).app U ((Signed.signedD k p).app U a) x + a • (operator A).op U x :=
  (sub_eq_iff_eq_add.mp (recovered_symbol (P := charts A) (frame A) U a x).symm)

variable {A B}

def onForms (f : A.carrier ⟶ B.carrier) : (operator A).target ⟶ (operator B).target :=
  recoveredMap (P := charts A) (Q := charts B) (frame A) (frame B) f

theorem onForms_apply (f : A.carrier ⟶ B.carrier) (U : (Z).Opens)
    (w : Sec (Signed.canonical k) U) (x : Sec A.carrier U) :
    (onForms (A := A) (B := B) f).val.app (op U) ((product A).app U w x) =
      (product B).app U w (f.val.app (op U) x) :=
  recovered_map (P := charts A) (Q := charts B) (frame A) (frame B) f U w x

theorem signed_iff (f : A.carrier ⟶ B.carrier) :
    Commutes (operator A).op (operator B).op f (onForms (A := A) (B := B) f) ↔
      Preserves A B f :=
  recovered_horizontal (frame A) (frame B) (frame_realizes A) (frame_realizes B) f

theorem form_forced (f : A.carrier ⟶ B.carrier) (g : (operator A).target ⟶ (operator B).target)
    (h : Commutes (operator A).op (operator B).op f g) :
    onForms (A := A) (B := B) f = g := by
  let L := realizeConnections k p
  have t := (commutes_rebase (A := L.obj (charts A)) (B := L.obj (charts B))
    (frame A) (frame B) f g).mp h
  exact Signed.tensor_unique (P := charts A) (Q := charts B) _ _
    (Signed.horizontal_tensor (P := charts A) (Q := charts B) _ _ t)

end
end GLCAffineCartier.ChartAffine
