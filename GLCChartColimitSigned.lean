import GLCChartColimitTransport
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

theorem section_witness {A B : Obj k} (g : A ⟶ B) :
    Witness (LinearPost.nerve k) (edge (PathRect.back g)) := by
  obtain ⟨a,b,z⟩ := withPath_faces (proj g) (PathRect.back g) (shrink g)
    (deformation g).2.1 _ (deformation g).1
  obtain ⟨l,r,t⟩ := triangle_faces (PathRect.back g) (proj g)
  rw [back_proj] at t
  refine ⟨_,_,l,b,r.trans a.symm,t.trans ?_,z.trans ?_⟩
  · exact (ConeRotation.identity_edge _).trans
      (congrArg ((LinearPost.nerve k).σ 0) (qedge (PathRect.back g)).src_eq.symm)
  exact (ConeRotation.identity_edge _).trans
    (congrArg ((LinearPost.nerve k).σ 0) (qedge (PathRect.back g)).tgt_eq.symm)

namespace Signed
open BranchRect.Sample
local notation "N" => LinearPost.nerve ℚ
open Spaces (applyCone)
variable {d : BranchRect.K (Fin 3) ⟶ LinearPost.nerve ℚ} {c : ConeData d 1}

theorem tip (e : BranchRect.input c = tiles) :
    c.tip = edge EqualRect.Signed.h := by
  have h := congrArg BranchRect.Input.right e
  exact (BranchRect.node_tip c CategoryTheory.Limits.WalkingParallelFamily.one).symm.trans
    ((congrArg ((N).δ 0) h).trans (triangle_faces _ _).2.1)

theorem universal (e : BranchRect.input c = tiles) :
    Universal (X:=under (d ≫ toKan ℚ)) (applyCone (toKan ℚ) c) := by
  letI := Spaces.quasicategory.{0}
  apply (criterion (applyCone (toKan ℚ) c)).mpr
  apply FiniteSubcomplex.Envelope.witness_map (toKan ℚ) (e:=c.tip)
  rw [tip e]
  exact section_witness _

theorem regression :
    ∃ (d : BranchRect.K (Fin 3) ⟶ N) (c : ConeData d 1)
      (r : BranchRect.Steps (BranchRect.input c)),
      BranchRect.input c = tiles ∧ Function.Injective r.j ∧
      (∀ i j, r.j i ≫ r.fork.π = r.j j ≫ r.fork.π) ∧
      Universal (X:=under (d ≫ toKan ℚ)) (applyCone (toKan ℚ) c) ∧
      IsColimitVertex (strictD r ≫ toKan ℚ) (applyCone (toKan ℚ) (cone r)) := by
  letI := Spaces.quasicategory.{0}
  obtain ⟨d,c,e⟩ := BranchRect.realize tiles
  obtain ⟨r⟩ := BranchRect.assemble (BranchRect.input c)
  exact ⟨d,c,r,e,faithful separates e r,r.common,universal e,
    (GLCFoundations.ChartColimit.chart_iff (toKan ℚ) r).mp (universal e)⟩

end Signed

end GLCFoundations.ChartColimit
