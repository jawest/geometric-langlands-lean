import GLCApexLiftTargets

/-! # Transport the contraction to an arbitrary target cocone -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Transport
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule

variable {k : Type u} [Field k] (T X : Ch k) {m n p q : ℕ} {t s : SimplexCategoryᵒᵖ}
open Cocones.Assembly PathExtension EndpointPath

variable (v : (fiber T X) _⦋0⦌)

def link : I ⟶ fiber T X where
  app t i := (Sweep.contract T X).app t (Cylinder.point v t,i)
  naturality := by
    intro s t φ
    funext i
    have h : (fiber T X).map φ (Cylinder.point v s) = Cylinder.point v t :=
      (congrFun ((constant I v).naturality φ) i).symm
    exact (congrArg (fun x => (Sweep.contract T X).app t (x,I.map φ i)) h.symm).trans
      (congrFun ((Sweep.contract T X).naturality φ) (Cylinder.point v s,i))

abbrev path := (link T X v).app (op ⦋1⦌) (ULift.up (𝟙 _))

theorem endpoints :
    (fiber T X).δ 1 (path T X v) = v ∧
    (fiber T X).δ 0 (path T X v) = (strictFamily T X).app _ ((Sweep.recover T X).app _ v) := by
  have e (j : Fin 2) : (fiber T X).δ j (path T X v) =
      (endpoint _ j.rev ≫ Sweep.contract T X).app (op ⦋0⦌) v := by
    rw [← point_zero v]
    change (fiber T X).map _ ((link T X _).app _ _) = _
    rw [← FunctorToTypes.naturality,point_zero]
    have h : I.map (SimplexCategory.δ j).op (ULift.up (𝟙 _)) = Span.clock (op ⦋0⦌) j.rev := by
      apply ULift.ext
      change (_ : ⦋0⦌ ⟶ ⦋1⦌) = _
      ext i : 3; fin_cases i; fin_cases j <;> rfl
    rw [h]
    exact congrArg (fun w => (Sweep.contract T X).app (op ⦋0⦌) (w,Span.clock _ j.rev)) (point_zero v)
  exact ⟨(e 1).trans (congrFun (NatTrans.congr_app (Sweep.contract_zero T X) _) v),
    (e 0).trans (congrFun (NatTrans.congr_app (Sweep.contract_one T X) _) v)⟩

theorem fixed_target :
    Cylinder.Shrinks (Cylinder.Mapped (root X) v.val) := by
  let a := triangle T X v (path T X v)
  let b := (incl T X).app _ a
  let E := full X
  have h : E.δ 1 b = E.σ 0 v.val := congrArg Subtype.val (middle T X v _)
  have g : E.δ 2 b = (path T X v).val :=
    congrArg Subtype.val (leading T X v _ (endpoints T X v).1)
  have l : E.δ 1 (E.δ 2 b) = v.val := by
    rw [g];exact congrArg Subtype.val (endpoints T X v).1
  have r : E.δ 1 (E.δ 0 b) = (direct T X).app _ ((Sweep.recover T X).app _ v) := by
    have u : E.δ 0 (E.δ 2 b) = E.δ 1 (E.δ 0 b) :=
      congrFun (E.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)) _
    rw [← u,g]; exact congrArg Subtype.val (endpoints T X v).2
  have d : E.δ 0 (E.δ 0 b) = v.val := by
    have u : E.δ 0 (E.δ 1 b) = E.δ 0 (E.δ 0 b) :=
      congrFun (E.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide)) _
    rw [← u,h];exact congrFun (E.δ_comp_σ_self (i := (0 : Fin 1))) _
  exact Cylinder.retract (Cylinder.out_left (root X)) b h l r d (strict_shrinks T X _)

end GLCFoundations.FieldStages.Weights.Transport
