import GLCAffineCartierCanonicalTensor

/-!
# Horizontal morphisms preserve the signed tensor pairing

The Leibniz identity determines the pairing on differentials. These
generate the signed twist locally, so the map on targets of a horizontal
square is tensoring the underlying module map with the identity.
-/

open CategoryTheory Opposite AlgebraicGeometry
open GLC1.ProjectiveLine.TwoChart (model)
namespace GLCAffineCartier.Signed
open Forms Regular Geometry TwoChart Descent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]
local notation "Z" => model k
local notation "D" => signedD k p

section
variable (P : Connections k p)
local notation "M" => sheaf (forgetPair P)

def pairing : Bilinear (canonical k) M (forms P) := (canonical_tensor P).choose

theorem pairing_tensor : IsTensor (pairing P) := (canonical_tensor P).choose_spec.1

theorem pairing_symbol (U : (Z).Opens) (a : Γ(Z, U)) (x : Sec M U) :
    (pairing P).app U ((D).app U a) x = nabla P U (a • x) - a • nabla P U x :=
  (sub_eq_iff_eq_add.mpr ((canonical_tensor P).choose_spec.2 U a x)).symm

end

variable {P Q : Connections k p}
local notation "M" => sheaf (forgetPair P)
local notation "M₂" => sheaf (forgetPair Q)

theorem horizontal_tensor (f : M ⟶ M₂) (g : forms P ⟶ forms Q)
    (h : Commutes (nabla P) (nabla Q) f g) (U : (Z).Opens) (w : Sec (canonical k) U)
    (x : Sec M U) :
    g.val.app (op U) ((pairing P).app U w x) =
      (pairing Q).app U w (f.val.app (op U) x) := by
  unfold Commutes at h
  have aux (V : (Z).Opens) (a : Γ(Z, V)) (y : Sec M V) :
      g.val.app (op V) ((pairing P).app V ((D).app V a) y) =
        (pairing Q).app V ((D).app V a) (f.val.app (op V) y) := by
    have hf : f.val.app (op V) (a • y) = a • f.val.app (op V) y := (f.val.app (op V)).hom.map_smul _ _
    have hg : g.val.app (op V) (a • nabla P V y) = a • g.val.app (op V) (nabla P V y) :=
      (g.val.app (op V)).hom.map_smul _ _
    rw [pairing_symbol, pairing_symbol, map_sub, h, hf, hg, h]
  apply (atlas k).detect (N := forms Q) (U := U)
  intro V i hv
  rw [← PresheafOfModules.naturality_apply, (pairing P).res, (pairing Q).res,
    ← PresheafOfModules.naturality_apply]
  obtain ⟨a, b, hb⟩ := signed_generator p V hv ((canonical k).val.map i.op w)
  rw [← hb, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, aux]

theorem descended_tensor (f : P ⟶ Q) (U : (Z).Opens) (w : Sec (canonical k) U)
    (x : Sec M U) :
    (descend (formFrame k) (forgetMap f)).val.app (op U) ((pairing P).app U w x) =
      (pairing Q).app U w ((descend (ordinary k) (forgetMap f)).val.app (op U) x) := by
  apply horizontal_tensor (P := P) (Q := Q)
  exact (horizontal_iff (P := P) (Q := Q) (forgetMap f)).mpr
    ⟨f, rfl, fun _ h => forget_injective h⟩

end
end GLCAffineCartier.Signed
