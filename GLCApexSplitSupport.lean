import GLCApexSplitWall
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace GLCFoundations.ApexSplit
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones FilteredField
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides single)
open FilteredField.Windows (flat Batch)
open FilteredField.Wide (objAt tip leg_exists post readPost)
open FieldStages (model)
open Neighborhood (Window)
open ApexNet (Index)
variable {k : Type u} [Field k] {X Y A B T : Ch k} {K : SSet.{u+1}}
  {n : ℕ} {d : K ⟶ ambient k}
variable {J : Type u} [SmallCategory J] {g : shape J ⟶ ambient k}

open Spaces.Straight (Hom ends Rim)
open SpaceBridge (Cell)
open MonoidalCategory PathExtension
variable {I : Type u} [Preorder I] [IsFiltered I] (bnd : Bounds I)
  {P : SSet.{u}} {D : shape I ⟶ ambient k} {w : ConeData D 0}
  (hw : IsColimitVertex D w) (a : PerfectNerve.Good A)

theorem subCount (c : Countable (Cell P)) (B : P.Subcomplex) :
    Countable (Cell (B : SSet)) := by
  haveI (i j : ℕ) : Finite (⦋i⦌ ⟶ ⦋j⦌) := Rungs.operators i j
  haveI each (m : ℕ) : Countable (P _⦋m⦌) := by
    apply Function.Surjective.countable (f:=fun z : Σ v : Cell P, (⦋m⦌ ⟶ ⦋v.1⦌) => P.map z.2.op z.1.2.val)
    intro x
    obtain ⟨l,f,_,y,rfl⟩ := P.exists_nonDegenerate x
    exact ⟨⟨⟨l,y⟩,f⟩,rfl⟩
  haveI t (m : ℕ) : Countable ((B : SSet) _⦋m⦌) :=
    inferInstanceAs (Countable (Subtype (fun x : P _⦋m⦌ => x ∈ B.obj _)))
  unfold Cell
  infer_instance

include hw a bnd

/-- A whole homotopy, including its endpoint conditions, descends up
to homotopy of the cylinder. Endpoints in the stage are exact. -/
theorem descendPath (fin : Countable (Cell P)) {i : I}
    (f : Fin 2 → (P ⟶ (R A).obj (Wide.stage D i)))
    (H : P ⊗ EndpointPath.I ⟶ (R A).obj (tip w))
    (e : ∀ s, endpoint P s ≫ H = f s ≫ (R A).map (Wide.inc w i)) :
    ∃ j, ∃ p : i ⟶ j, ∃ G : P ⊗ EndpointPath.I ⟶ (R A).obj (Wide.stage D j),
      (∀ s, endpoint P s ≫ G = f s ≫ (R A).map (Wide.along D p)) ∧
      Hom H (G ≫ (R A).map (Wide.inc w j)) := by
  have r : (Rim P).ι ≫ H = ends f ≫ (R A).map (Wide.inc w i) := by
    apply Spaces.Straight.side_ext
    intro s
    rw [← assoc,← assoc,Spaces.Straight.side_ends]
    exact e s
  have q : Hom ((Rim P).ι ≫ H) (ends f ≫ (R A).map (Wide.inc w i)) := by
    rw [r]
    exact ⟨Spaces.Straight.fst _ ≫ ends f ≫ (R A).map (Wide.inc w i),rfl,rfl⟩
  obtain ⟨j,p,G,l,t⟩ := liftRelative bnd hw a (countCylinder fin) _ (subCount (countCylinder fin) _)
    H (i:=i) (ends f) q
  refine ⟨j,p,G,fun s => ?_,t⟩
  have h := congrArg (fun v => Spaces.Straight.side P s ≫ v) l
  dsimp only at h
  rw [← assoc,← assoc,Spaces.Straight.side_ends] at h
  exact h

end GLCFoundations.ApexSplit
