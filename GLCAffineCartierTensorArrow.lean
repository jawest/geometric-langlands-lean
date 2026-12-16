import GLCAffineCartierSignedMaps
import GLCAffineCartierRoundTrip

/-!
# Maps on the signed tensor targets

Use the universal property of the sheaf tensor pairing to define the
map on targets from any map of source sheaves. This construction is
independent of horizontality.
-/

open CategoryTheory AlgebraicGeometry Opposite
open GLC1.ProjectiveLine.TwoChart (model)
namespace GLCAffineCartier.Signed
open TwoChart Geometry Regular Forms Descent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000

section
variable {Z : Scheme.{u}} {L M N T : Z.Modules}

def onSecond (b : Bilinear L N T) (f : M ⟶ N) : Bilinear L M T where
  app U := {
    toFun := fun w => (b.app U w).comp
      (show Sec M U →ₗ[Γ(Z, U)] Sec N U from (f.val.app (op U)).hom)
    map_add' := by
      intro w v
      ext x
      simp only [map_add, LinearMap.comp_apply, LinearMap.add_apply]
    map_smul' := by
      intro a w
      ext x
      simp only [map_smul, LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply] }
  res := by
    intro U V i w x
    change T.val.map i.op (b.app U w (f.val.app (op U) x)) = _
    rw [b.res, ← PresheafOfModules.naturality_apply]
    rfl

end

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]
  {P Q R : Connections k p}
local notation "Z" => model k
local notation:max "S" A:max => sheaf (forgetPair A)

def tensorMap (f : S P ⟶ S Q) : forms P ⟶ forms Q :=
  ((pairing_tensor P) (forms Q) (onSecond (pairing Q) f)).exists.choose

theorem tensor_apply (f : S P ⟶ S Q) (U : (Z).Opens)
    (w : Sec (canonical k) U) (x : Sec (S P) U) :
    (tensorMap (P := P) (Q := Q) f).val.app (op U) ((pairing P).app U w x) =
      (pairing Q).app U w (f.val.app (op U) x) :=
  ((pairing_tensor P) (forms Q) (onSecond (pairing Q) f)).exists.choose_spec U w x

theorem tensor_unique (f : S P ⟶ S Q) (g : forms P ⟶ forms Q)
    (h : ∀ U w x, g.val.app (op U) ((pairing P).app U w x) =
      (pairing Q).app U w (f.val.app (op U) x)) :
    tensorMap (P := P) (Q := Q) f = g :=
  ((pairing_tensor P) (forms Q) (onSecond (pairing Q) f)).unique (tensor_apply f) h

theorem tensor_id (P : Connections k p) :
    tensorMap (P := P) (Q := P) (𝟙 (S P)) = 𝟙 (forms P) :=
  tensor_unique _ _ (fun _ _ _ => rfl)

theorem tensor_comp (f : S P ⟶ S Q) (g : S Q ⟶ S R) :
    tensorMap (P := P) (Q := R) (f ≫ g) =
      tensorMap (P := P) (Q := Q) f ≫ tensorMap (P := Q) (Q := R) g := by
  apply tensor_unique
  intro U w x
  exact (congrArg ((tensorMap g).val.app (op U)) (tensor_apply f U w x)).trans
    (tensor_apply g U w _)

end
end GLCAffineCartier.Signed
