import GLCChartColimitTriangle
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ChartColimit
open CoherentNerve CoherentNerve.Cocones Assembly
open Span.Under (RightInitial)
open Cylinder (Witness)
open FilteredField
open Lifting (BeforeLast)
variable {S X Y K L : SSet.{u+1}} {k : Type u} [Field k]

open scoped LinearPost
open LinearPost PathRect
local notation "N" => LinearPost.nerve k
variable {J : Type} {d : BranchRect.K.{u+1} J ⟶ LinearPost.nerve k}
  {c : ConeData d 1}

theorem projection {A B : Obj k} (g : A ⟶ B) : Witness N (edge (proj g)) := by
  obtain ⟨a,b,z⟩ := withPath_faces (proj g) (PathRect.back g) (shrink g)
    (deformation g).2.1 _ (deformation g).1
  obtain ⟨l,r,t⟩ := triangle_faces (PathRect.back g) (proj g)
  rw [back_proj] at t
  refine ⟨_,_,a,r,b.trans l.symm,z.trans ?_,t.trans ?_⟩
  · exact (ConeRotation.identity_edge _).trans
      (congrArg ((N).σ 0) (qedge (proj g)).src_eq.symm)
  exact (ConeRotation.identity_edge _).trans
    (congrArg ((N).σ 0) (qedge (proj g)).tgt_eq.symm)

theorem diagonal (p : BranchRect.Steps (BranchRect.input c)) :
    (N).δ 1 (PairRect.corner c.tip) = edge p.h := by
  let T := (BranchRect.input c).right
  have e : (N).δ 0 (DoubleRect.turn T) = PairRect.corner c.tip :=
    (bridge_faces T).1.trans (congrArg PairRect.corner (BranchRect.node_tip c _))
  rw [← e]
  exact ((N).δ_comp_δ_apply (i:=0) (j:=1) (by decide) (DoubleRect.turn T)).symm.trans
    ((congrArg ((N).δ 0) ((bridge_faces T).2.2.1.trans p.right)).trans
      (triangle_faces _ _).2.1)

theorem cancel [SSet.Quasicategory S] (q : N ⟶ S)
    (p : BranchRect.Steps (BranchRect.input c)) :
    Witness S (q.app _ c.tip) ↔ Witness S (q.app _ (edge p.h)) := by
  let t := PairRect.corner c.tip
  have m (i : Fin 3) : S.δ i (q.app _ t) = q.app _ ((N).δ i t) :=
    (congrFun (q.naturality (SimplexCategory.δ i).op) t).symm
  have l : (N).δ 0 t = c.tip :=
    (withPath_faces _ _ _ (walk_end _) _ (walk_start _)).2.1.trans (edge_arrow _)
  have u := ChartColimit.pre (q.app _ t) (by
    rw [m,(BranchRect.projected_column _).1]
    exact FiniteSubcomplex.Envelope.witness_map q (projection _))
  rw [m,m,l,diagonal p] at u
  exact u

end GLCFoundations.ChartColimit
