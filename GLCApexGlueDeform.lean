import GLCApexGlueMaps
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace GLCFoundations.ApexGlue
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones FilteredField
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides single)
open FilteredField.Windows (flat Batch)
open FilteredField.Wide (objAt tip leg_exists post readPost)
open Neighborhood (Window)
open ApexNet (Index)
variable {k : Type u} [Field k] {X Y A B T : Ch k} {K : SSet.{u+1}}
  {n : ℕ} {d : K ⟶ ambient k}

open MonoidalCategory PathExtension EndpointPath Assembly
open SpaceBridge (Out)
open ChosenFiniteProducts (toUnit)

theorem constant_first {S : SSet.{u+1}} (v : S _⦋0⦌) (n : ℕ) :
    ApexNet.start (S.map (down n).op v) = v := by
  unfold ApexNet.start
  rw [← FunctorToTypes.map_comp_apply,← op_comp]
  exact ApexNet.start_zero v

theorem right_first {S : SSet.{u+1}} {v w : S _⦋0⦌} (z : Right.space v w _⦋n⦌) :
    ApexNet.start z.val = v := by
  have q := z.property.1
  change S.map (Right.initial n).op z.val = S.map (down n).op v at q
  have e := congrArg (fun y : S _⦋n⦌ => ApexNet.start y) q
  refine Eq.trans ?_ (e.trans (constant_first v n))
  dsimp only
  unfold ApexNet.start
  rw [← FunctorToTypes.map_comp_apply,← op_comp]
  rfl

/-- Every full right mapping space out of an initial vertex in the
cocone category lifts boundaries, in all dimensions. -/
theorem boundaries {b : ConeData d 0} (hb : IsColimitVertex d b) (y : ConeData d 0) :
    Covers (toUnit (Out b y)) := by
  constructor
  · intro z
    obtain ⟨l,s,t⟩ := Square.initial_edge hb y
    obtain ⟨j,_⟩ := vertex _ s t
    exact ⟨j,Subsingleton.elim (α:=PUnit.{u+2}) _ _⟩
  intro n w _ _
  have start (j : Fin (n+2)) : ApexNet.start ((lastShell w).face j.succ) = b := by
    change ApexNet.start (lastFaces w j.succ) = b
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.succ_last,last_fixed]
      exact constant_first (S:=under d) b _
    | cast i =>
      change ApexNet.start (lastFaces w i.succ.castSucc) = b
      rw [last_old]
      exact right_first _
  obtain ⟨z,_,h⟩ := ApexNet.fill (anchored_of_initial hb) (lastShell w) start
  have old (j : Fin (n+2)) : (under d).δ j.castSucc z = (w.face j).val :=
    (h _).trans (last_old w j)
  refine ⟨⟨z,?_,?_⟩,?_,Subsingleton.elim (α:=PUnit.{u+2}) _ _⟩
  · erw [Lifting.initial_face]; exact (h _).trans (last_fixed w)
  · have j : Right.tip n ≫ SimplexCategory.δ (0 : Fin (n+2)).castSucc = Right.tip (n+1) := by
      rw [← Lifting.extend_face]; ext t : 3; exact Right.extend_tip _
    change (under d).map (Right.tip (n+1)).op z = y
    rw [← j,op_comp,FunctorToTypes.map_comp_apply]
    exact (congrArg ((under d).map (Right.tip n).op) (old 0)).trans (w.face 0).property.2
  intro j
  apply Subtype.ext
  rw [← Lifting.right_face]
  exact old j

def Deforms {S : SSet.{u+1}} (f : S ⟶ S) :=
  ∃ H : S ⊗ I ⟶ S, endpoint _ 0 ≫ H = 𝟙 _ ∧ endpoint _ 1 ≫ H = f

theorem deform {b : ConeData d 0} (hb : IsColimitVertex d b) {y : ConeData d 0}
    (f : Out b y ⟶ Out b y) : Deforms f := by
  let g : Fin 2 → (Out b y ⟶ Out b y) := Fin.cases (𝟙 _) (fun _ => f)
  obtain ⟨H,_,p⟩ := (boundaries hb y).cylinder (toUnit _) g (fun _ => rfl)
  exact ⟨H,p 0,p 1⟩

end GLCFoundations.ApexGlue
