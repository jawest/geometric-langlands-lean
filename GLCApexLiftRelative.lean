import GLCApexLiftStraighten

/-! # Lift the return square to contract over a specified strict family -/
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
theorem relative (e : a ≫ Cylinder.out (root X) = y ≫ direct T X) :
    ∃ F : B ⊗ I ⟶ Slice (root X), endpoint _ 0 ≫ F = a ∧
      endpoint _ 1 ≫ F = y ≫ joinMap T X ∧
      F ≫ Cylinder.out (root X) = hold _ ≫ y ≫ direct T X := by
  obtain ⟨z,f,w,h₀,h₁,hw,w₀,w₁⟩ := straighten T X a y e
  let r := Cylinder.out (root X)
  let b := loop T X w ≫ direct T X
  let returnMap := ((endpoint B 1) ▷ I) ≫ loop T X w ≫ joinMap T X
  let g : Fin 2 → (B ⊗ I ⟶ Slice (root X)) := Fin.cases (hold B ≫ a) (fun _ => returnMap)
  have hf (t) (x : B.obj t) (i : I.obj t) : r.app t (f.app t (x,i)) = b.app t ((x,i),Span.clock t 0) :=
    (congrFun (NatTrans.congr_app hw t) (x,i)).trans (congrArg ((direct T X).app t)
      (loop_zero T X w (x,i)).symm)
  have hg (j t) (x : B.obj t) (i : I.obj t) :
      r.app t ((g j).app t (x,i)) = b.app t ((x,Span.clock t j),i) := by
    fin_cases j
    · exact (congrFun (NatTrans.congr_app e t) x).trans (congrArg ((direct T X).app t)
        ((congrFun (NatTrans.congr_app w₀ t) x).symm.trans (loop_left T X w x i).symm))
    exact congrFun (NatTrans.congr_app (join_out T X) t)
      ((loop T X w).app t ((x,Span.clock t 1),i))
  have he (j t) (x : B.obj t) : (g j).app t (x,Span.clock t 0) = f.app t (x,Span.clock t j) := by
    fin_cases j
    · exact (congrFun (NatTrans.congr_app h₀ t) x).symm
    exact (congrArg ((joinMap T X).app t) ((loop_zero T X w (x,Span.clock t 1)).trans
      (congrFun (NatTrans.congr_app w₁ t) x))).trans (congrFun (NatTrans.congr_app h₁ t) x).symm
  obtain ⟨F,hF,d⟩ := film (Cylinder.out_left (root X)) b f g hf hg he
  refine ⟨F,?_,?_,?_⟩ <;> apply NatTrans.ext <;> funext t x
  · exact d 0 t x
  · exact (d 1 t x).trans (congrArg ((joinMap T X).app t)
      ((loop_one T X w (x,Span.clock t 1)).trans (congrFun (NatTrans.congr_app w₀ t) x)))
  exact (hF t x.1 x.2).trans (congrArg ((direct T X).app t)
    ((loop_one T X w x).trans (congrFun (NatTrans.congr_app w₀ t) x.1)))

end GLCFoundations.FieldStages.Weights.Transport
