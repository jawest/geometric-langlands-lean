import GLCApexLiftRelative

/-! # Contraction at strict targets and an affine retraction triangle -/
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

theorem strict_shrinks (y : (Sweep.maps T X) _⦋0⦌) :
    Cylinder.Shrinks (Cylinder.Mapped (root X) ((direct T X).app _ y)) := by
  let r := Cylinder.out (root X)
  let v := (direct T X).app _ y
  let B := Cylinder.fiber r v
  let m := constant (B : SSet) y
  have e : B.ι ≫ r = m ≫ direct T X := by
    apply NatTrans.ext
    funext t w
    exact w.property.trans (point_map (direct T X) y t).symm
  obtain ⟨F,l,u,h⟩ := relative T X B.ι m e
  let a := (joinMap T X).app _ y
  have eq : r.app _ a = v := congrFun (NatTrans.congr_app (join_out T X) _) y
  let c := Cylinder.inside (p := r) (q := v) (constant (𝟙_ SSet) a)
    (fun t _ => (point_map r a t).trans (congrArg (fun z => Cylinder.point z t) eq))
  have hf (t) (w : ((B : SSet) ⊗ I : SSet).obj t) :
      r.app t (F.app t w) = Cylinder.point v t :=
    (congrFun (NatTrans.congr_app h t) w).trans (point_map (direct T X) y t)
  refine ⟨c,Cylinder.inside F hf,?_,?_⟩
  · exact fun t w => Subtype.ext (congrFun (NatTrans.congr_app l t) w)
  exact fun t w => Subtype.ext ((congrFun (NatTrans.congr_app u t) w).trans
    (point_map (joinMap T X) y t))

variable (v : (fiber T X) _⦋0⦌) (e : (fiber T X) _⦋1⦌)

def triangle := Sweep.affine T X ((fiber T X).σ 1 e)
  ((fiber T X).σ 0 ((fiber T X).σ 0 v)) ((fiber T X).σ 0 e)

theorem affine_face (j : Fin 3) (a b c : (fiber T X) _⦋2⦌) :
    (fiber T X).δ j (Sweep.affine T X a b c) =
      Sweep.affine T X ((fiber T X).δ j a) ((fiber T X).δ j b) ((fiber T X).δ j c) :=
  (Sweep.affine_pull T X a b c (SimplexCategory.δ j)).symm

theorem middle : (fiber T X).δ 1 (triangle T X v e) = (fiber T X).σ 0 v := by
  unfold triangle
  refine (affine_face T X 1 _ _ _).trans ?_
  rw [show (fiber T X).δ 1 ((fiber T X).σ 1 e) = e from
    congrFun ((fiber T X).δ_comp_σ_self (i := (1 : Fin 2))) _]
  have a (x : (fiber T X) _⦋1⦌) : (fiber T X).δ 1 ((fiber T X).σ 0 x) = x :=
    congrFun ((fiber T X).δ_comp_σ_succ (i := (0 : Fin 2))) _
  rw [a,a,Sweep.first_cancel]

theorem leading (h : (fiber T X).δ 1 e = v) : (fiber T X).δ 2 (triangle T X v e) = e := by
  unfold triangle
  refine (affine_face T X 2 _ _ _).trans ?_
  have u (x : (fiber T X) _⦋1⦌) : (fiber T X).δ 2 ((fiber T X).σ 0 x) =
      (fiber T X).σ 0 ((fiber T X).δ 1 x) :=
    congrFun ((fiber T X).δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)) _
  rw [u,u,h,show (fiber T X).δ 1 ((fiber T X).σ 0 v) = v from
    congrFun ((fiber T X).δ_comp_σ_succ (i := (0 : Fin 1))) _,Sweep.second_cancel]
  exact congrFun ((fiber T X).δ_comp_σ_succ (i := (1 : Fin 2))) _

end GLCFoundations.FieldStages.Weights.Transport
