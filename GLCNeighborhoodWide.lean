import GLCNeighborhoodWindows
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.Neighborhood
open scoped Classical
open CoherentNerve CoherentNerve.Cocones FilteredField
open Rungs (Cell Core FiniteCones hull)
variable {K L P : SSet.{u+1}} {n m : ℕ} {A B : K.Subcomplex}

namespace Example
open RayCone.Example (sheet cell genuine)

/-- A countable product with uncountably many distinct labelled
triangles. Evaluation retains the signed rational test from RayCone. -/
def wide : SSet.{1} where
  obj t := ℕ → sheet.obj t
  map θ x i := sheet.map θ (x i)
  map_id _ := funext fun x => funext fun i => FunctorToTypes.map_id_apply sheet (x i)
  map_comp _ _ := funext fun x => funext fun i => FunctorToTypes.map_comp_apply _ _ _ (x i)

def atCoord (i : ℕ) : wide ⟶ sheet where
  app _ x := x i
  naturality _ _ _ := rfl

def diagonal : sheet ⟶ wide where
  app _ x _ := x
  naturality _ _ _ := rfl

theorem quasi : SSet.Quasicategory wide where
  hornFilling' n j f l r := by
    letI := RayCone.Example.quasi
    choose g hg using fun i => SSet.Quasicategory.hornFilling l r (f ≫ atCoord i)
    refine ⟨{app t x i := (g i).app t x
             naturality := ?_},?_⟩
    · intro t s θ
      funext x i
      exact congrFun ((g i).naturality θ) x
    apply NatTrans.ext
    funext t x i
    exact congrFun (NatTrans.congr_app (hg i) t) x

def cone {P : SSet.{1}} (f : P ⟶ wide) : EndCap f where
  top i := (RayCone.Example.combine (f ≫ atCoord i)).top
  add x i := (RayCone.Example.combine (f ≫ atCoord i)).add x
  head x := funext fun i => (RayCone.Example.combine (f ≫ atCoord i)).head x
  tail x := funext fun i => (RayCone.Example.combine (f ≫ atCoord i)).tail x
  pull θ x := funext fun i => (RayCone.Example.combine (f ≫ atCoord i)).pull θ x

theorem filtered : coneCondition wide := Rungs.join_iff.mp (fun _ f => ⟨cone f⟩)

def labels (v : ℕ → ℕ) : wide _⦋2⦌ := fun i => cell (v i + 1) 1 0

def read (x : wide _⦋2⦌) (i : ℕ) : ℕ := (x i).1.down (𝟙 _)

theorem recover (v : ℕ → ℕ) (i : ℕ) : read (labels v) i = v i + 1 :=
  Rungs.Example.read _

theorem genuine_labels (v : ℕ → ℕ) : labels v ∈ wide.nonDegenerate 2 := by
  intro e
  apply genuine (v 0 + 1) (Nat.succ_ne_zero _) 1 0
  rw [wide.degenerate_eq_iUnion_range_σ] at e
  rw [sheet.degenerate_eq_iUnion_range_σ]
  obtain ⟨j,x,t⟩ := Set.mem_iUnion.mp e
  exact Set.mem_iUnion.mpr ⟨j,x 0,congrFun t 0⟩

theorem fixed_edges (v w : ℕ → ℕ) (i : Fin 3) :
    wide.δ i (labels v) = wide.δ i (labels w) := by
  funext j
  exact Prod.ext ((Rungs.Example.empty_edge _ i).trans
    (Rungs.Example.empty_edge _ i).symm) rfl

theorem missing (W : Window wide) : ∃ v, labels v ∉ W.val.obj (op ⦋2⦌) := by
  let X := (W.val : SSet) _⦋2⦌
  letI : Countable X := Rungs.cells_count W.property.1 2
  by_cases h : Nonempty X
  · obtain ⟨f,hf⟩ := exists_surjective_nat X
    let v (i : ℕ) := read (f i).val i
    refine ⟨v,fun e => ?_⟩
    obtain ⟨j,k⟩ := hf ⟨labels v,e⟩
    have t : v j = v j + 1 :=
      (congrArg (fun y : X => read y.val j) k).trans (recover v j)
    exact (Nat.succ_ne_self _) t.symm
  exact ⟨fun _ => 0,fun e => h ⟨⟨_,e⟩⟩⟩

/-- A countable family misses a genuine 2-simplex even though the
union of the entire family of windows covers in every degree. -/
theorem escape (a : ℕ → Window wide) :
    ∃ v, labels v ∈ wide.nonDegenerate 2 ∧ (∀ j, labels v ∉ (a j).val.obj (op ⦋2⦌)) ∧
      ∃ W : Window wide, labels v ∈ W.val.obj (op ⦋2⦌) := by
  letI := quasi
  obtain ⟨W,e⟩ := upper filtered a
  obtain ⟨v,w⟩ := missing W
  exact ⟨v,genuine_labels v,fun j t => w ((show (a j).val ≤ W.val from e j) _ t),
    covers filtered _ _⟩

end Example

end GLCFoundations.Neighborhood
