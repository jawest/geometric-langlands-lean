import GLCApexLiftVertex

/-! # Lift a return edge of cocones while keeping the apex arrow fixed -/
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
open Span.Under (Malcev pathFiber pairPath pathMap baseMap pairPath_base pairPath_run path_ext)
open ConeTrack (rightIso rightDeformation intoRight fromRight intoRight_fromRight)

variable (v : (fiber T X) _⦋0⦌)
abbrev actual := Right.space (root X) v.val
theorem target_proj : (proj X).app _ v.val = point T := v.property.trans (point_zero _)

def projection : actual T X v ⟶ Sweep.outgoing T X :=
  Reflection.onRight (proj X) (root_proj X) (target_proj T X v)

abbrev vertex := (Sweep.recover T X).app _ v
abbrev chosen := (joinMap T X).app _ (vertex T X v)

theorem backtrack :
    ∃ c : (fiber T X) _⦋1⦌, (fiber T X).δ 1 c = (strictFamily T X).app _ (vertex T X v) ∧
      (fiber T X).δ 0 c = v := by
  let a := triangle T X v (path T X v)
  let E := fiber T X
  refine ⟨E.δ 0 a,?_,?_⟩
  · have u : E.δ 0 (E.δ 2 a) = E.δ 1 (E.δ 0 a) :=
      congrFun (E.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)) _
    rw [← u,leading T X v _ (endpoints T X v).1]
    exact (endpoints T X v).2
  have u : E.δ 0 (E.δ 1 a) = E.δ 0 (E.δ 0 a) :=
    congrFun (E.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide)) _
  rw [← u,middle]
  exact congrFun (E.δ_comp_σ_self (i := (0 : Fin 1))) _

theorem lift_back :
    ∃ a : Slice (root X) _⦋0⦌, (Cylinder.out _).app _ a = v.val ∧
      (sliced (proj X) (root X)).app _ a = (sliced (proj X) (root X)).app _ (chosen T X v) := by
  obtain ⟨c,l,r⟩ := backtrack T X v
  let a := chosen T X v
  let w := (Cylinder.out (root X)).app _ a
  have e : w = ((strictFamily T X).app _ (vertex T X v)).val :=
    congrFun (NatTrans.congr_app (join_out T X) _) (vertex T X v)
  let b := (sliced (proj X) (root X)).app _ a
  let M := Base (proj X) (root X)
  have g : (Cylinder.out _).app _ b = point T :=
    (congrArg ((proj X).app _) e).trans (target_proj T X _)
  let u : M _⦋1⦌ := ⟨(c.val,Cylinder.point b (op ⦋1⦌)),by
    exact c.property.trans ((point_map (Cylinder.out _) b _).trans
      (congrArg (fun z => Cylinder.point z (op ⦋1⦌)) g)).symm⟩
  have p (j : Fin 2) : (M.δ j u).val.2 = b :=
    (congrFun ((constant Δ[1] b).naturality (SimplexCategory.δ j).op)
      (ULift.up (𝟙 _))).symm.trans (point_zero b)
  have d : M.δ 1 u = (Assembly.compare (proj X) (root X)).app _ a :=
    Subtype.ext (Prod.ext ((congrArg Subtype.val l).trans e.symm) (p 1))
  obtain ⟨z,_,h⟩ := lift_edge (compare_before (target_lifts _) (root X)) a u d
  have q : (Assembly.compare (proj X) (root X)).app _ ((Slice (root X)).δ 0 z) = M.δ 0 u :=
    (congrFun ((Assembly.compare _ _).naturality (SimplexCategory.δ 0).op) z).trans
      (congrArg (M.δ 0) h)
  exact ⟨_,(congrArg ((fst _ _).app _) q).trans (congrArg Subtype.val r),
    (congrArg ((snd _ _).app _) q).trans (p 0)⟩

end GLCFoundations.FieldStages.Weights.Transport
