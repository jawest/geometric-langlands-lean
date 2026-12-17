import GLCAffineCartierFullHorizontal

/-! Transport an operator from a recovered module sheaf. Keep the
existing target and conjugate only the maps between source sheaves. -/

open CategoryTheory AlgebraicGeometry Opposite
namespace GLCAffineCartier.Recovery
open Regular Descent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000

variable {Z : Scheme.{u}} {M N : Z.Modules} {A B : OperatorSheaf Z}
  (e : M ≅ A.source) (d : N ≅ B.source)

def rebase : OperatorSheaf Z where
  source := M
  target := A.target
  op U := (A.op U).comp (e.hom.val.app (op U)).hom.toAddMonoidHom
  res := by
    intro U V i x
    change A.op V (e.hom.val.app (op V) (M.val.map i.op x)) = _
    rw [PresheafOfModules.naturality_apply, A.res]
    rfl

def rebaseIso : rebase (A := A) e ≅ A where
  hom := { base := e.hom, form := 𝟙 _, horizontal := fun _ _ => rfl }
  inv := {
    base := e.inv
    form := 𝟙 _
    horizontal := by
      intro U x
      exact congrArg (A.op U) (iso_cancel e.symm U x).symm }
  hom_inv_id := OperatorMap.ext e.hom_inv_id (Category.id_comp _)
  inv_hom_id := OperatorMap.ext e.inv_hom_id (Category.id_comp _)

theorem commutes_rebase (f : M ⟶ N) (g : A.target ⟶ B.target) :
    Commutes (rebase (A := A) e).op (rebase (A := B) d).op f g ↔
      Commutes A.op B.op (e.inv ≫ f ≫ d.hom) g := by
  constructor
  · intro h U x
    exact (congrArg (fun y => g.val.app (op U) (A.op U y)) (iso_cancel e.symm U x).symm).trans
      (h U (e.inv.val.app (op U) x))
  · intro h U x
    exact (h U (e.hom.val.app (op U) x)).trans
      (congrArg (fun y => B.op U (d.hom.val.app (op U) (f.val.app (op U) y))) (iso_cancel e U x))

end
end GLCAffineCartier.Recovery
