import GLCApexLiftBridge

/-! # Straighten a family over strict endpoints to a path of strict families -/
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
variable {B : SSet.{u+1}} (a : B ⟶ Slice (root X)) (y : B ⟶ Sweep.maps T X)

theorem stationary (x : (Sweep.maps T X).obj t) (i : I.obj t) :
    (Sweep.contract T X).app t ((strictFamily T X).app t x,i) = (strictFamily T X).app t x :=
  congrFun (NatTrans.congr_app (Sweep.contract_relative T X) t) (x,i)

set_option maxHeartbeats 500000 in
theorem straighten (e : a ≫ Cylinder.out (root X) = y ≫ direct T X) :
    ∃ (z : B ⟶ Sweep.maps T X) (f : B ⊗ I ⟶ Slice (root X)) (w : B ⊗ I ⟶ Sweep.maps T X),
      endpoint _ 0 ≫ f = a ∧ endpoint _ 1 ≫ f = z ≫ joinMap T X ∧
      f ≫ Cylinder.out (root X) = w ≫ direct T X ∧
      endpoint _ 0 ≫ w = y ∧ endpoint _ 1 ≫ w = z := by
  obtain ⟨z,f,w,h₀,h₁,hw⟩ := joins T X a (y ≫ strictFamily T X) (by rw [Category.assoc];exact e)
  let r := Cylinder.out (root X)
  let g (j : Fin 2) := hold B ≫ endpoint B j ≫ f
  let b := (w ▷ I) ≫ Sweep.contract T X ≫ incl T X
  let side : Fin 2 → (B ⟶ Sweep.maps T X) := Fin.cases y (fun _ => z)
  have sw (j : Fin 2) : endpoint B j ≫ w = (side j) ≫ strictFamily T X := by
    have u : endpoint B j ≫ w ≫ incl T X = (side j) ≫ direct T X := by
      rw [← hw,← Category.assoc]
      fin_cases j
      · erw [h₀,e];rfl
      erw [h₁,Category.assoc,join_out];rfl
    apply NatTrans.ext
    funext t x
    exact Subtype.ext (congrFun (NatTrans.congr_app u t) x)
  have hg (j t) (x : B.obj t) (i : I.obj t) :
      r.app t ((g j).app t (x,i)) = b.app t ((x,Span.clock t j),i) := by
    have l := congrFun (NatTrans.congr_app hw t) (x,Span.clock t j)
    apply l.trans
    change (incl T X).app t ((endpoint B j ≫ w).app t x) =
      (incl T X).app t ((Sweep.contract T X).app t ((endpoint B j ≫ w).app t x,i))
    rw [sw]
    exact congrArg ((incl T X).app t) (stationary T X ((side j).app t x) i).symm
  have hf (t) (x : B.obj t) (i : I.obj t) : r.app t (f.app t (x,i)) = b.app t ((x,i),Span.clock t 0) :=
    (congrFun (NatTrans.congr_app hw t) (x,i)).trans (congrArg ((incl T X).app t)
      (congrFun (NatTrans.congr_app (Sweep.contract_zero T X) t) (w.app t (x,i))).symm)
  obtain ⟨F,hF,d⟩ := film (Cylinder.out_left (root X)) b f g hf hg (fun _ _ _ => rfl)
  refine ⟨z,F,w ≫ Sweep.recover T X,?_,?_,?_,?_,?_⟩
  · exact (show endpoint B 0 ≫ F = endpoint B 0 ≫ f from NatTrans.ext (funext fun t =>
      funext (fun x => d 0 t x))).trans h₀
  · exact (show endpoint B 1 ≫ F = endpoint B 1 ≫ f from NatTrans.ext (funext fun t =>
      funext (fun x => d 1 t x))).trans h₁
  · apply NatTrans.ext
    funext t x
    exact (hF t x.1 x.2).trans (congrArg ((incl T X).app t)
      (congrFun (NatTrans.congr_app (Sweep.contract_one T X) t) (w.app t x)))
  · rw [← Category.assoc,sw,Category.assoc,Sweep.recover_strict,Category.comp_id];rfl
  rw [← Category.assoc,sw,Category.assoc,Sweep.recover_strict,Category.comp_id];rfl

end GLCFoundations.FieldStages.Weights.Transport
