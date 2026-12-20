import GLCNeighborhoodTower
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

/-- Neighborhoods use the ordinary subcomplex order, including every
face and degeneracy. Each is a filtered quasicategory in its own right. -/
abbrev Window (K : SSet.{u+1}) :=
  {W : K.Subcomplex // Countable (Core (W : SSet)) ∧
    SSet.Quasicategory (W : SSet) ∧ FiniteCones (W : SSet)}

def coneCondition (K : SSet.{u+1}) : Prop :=
  ∀ {L : SSet.{u+1}}, Finite (Σ n, L.nonDegenerate n) → ∀ f : L ⟶ K,
    Nonempty (ConeData f 0)

theorem window_cones (W : Window K) : coneCondition (W.val : SSet) :=
  Rungs.join_iff.mp W.property.2.2

variable [SSet.Quasicategory K] (h : coneCondition K)

def grow (A : K.Subcomplex) (q : Countable (Cell (A : SSet))) : Window K :=
  let p : FiniteCones K := Rungs.join_iff.mpr h
  ⟨close p A,core_count (close_count p A q),close_quasi p A,close_cones p A⟩

include h

/-- A prescribed countable set of simplices of arbitrary dimensions. -/
theorem prescribed (s : Set (Cell K)) (q : s.Countable) :
    ∃ W : Window K, ∀ a ∈ s, a.2 ∈ W.val.obj (op ⦋a.1⦌) := by
  letI := q.to_subtype
  let f := fun a : s => a.val
  exact ⟨grow h (spanCells f) (span_count f),fun a e =>
    extends_seed (Rungs.join_iff.mpr h) (spanCells f) _ (contains f ⟨a,e⟩)⟩

theorem prescribed_core (s : Set (Σ n, K.nonDegenerate n)) (q : s.Countable) :
    ∃ W : Window K, ∀ a ∈ s, a.2.val ∈ W.val.obj (op ⦋a.1⦌) := by
  let f : Core K → Cell K := fun a => ⟨a.1,a.2.val⟩
  obtain ⟨W,w⟩ := prescribed h _ (q.image f)
  exact ⟨W,fun a e => w (f a) (Set.mem_image_of_mem f e)⟩

/-- Every countable simplicial parameter map factors through a single
window, on the nose in all dimensions. -/
theorem factor (q : Countable (Core L)) (f : L ⟶ K) :
    ∃ W : Window K, ∃ g : L ⟶ (W.val : SSet), g ≫ W.val.ι = f := by
  let y : Core L → Cell K := fun a => ⟨a.1,f.app _ a.2.val⟩
  obtain ⟨W,w⟩ := prescribed h _ (Set.countable_range y)
  exact ⟨W,into f (lands (A:=W.val) f (fun a => w (y a) (Set.mem_range_self _))),rfl⟩

/-- This includes the empty family and all countably indexed families. -/
theorem upper {J : Type*} [Countable J] (f : J → Window K) :
    ∃ W : Window K, ∀ j, f j ≤ W := by
  let a := fun j => (f j).val
  let q := sup_count a (fun j => all_cells (f j).property.1)
  exact ⟨grow h _ q,fun j => (le_iSup a j).trans (extends_seed (Rungs.join_iff.mpr h) _)⟩

theorem directed : Directed (· ≤ ·) (fun W : Window K => W.val) := by
  intro a b
  obtain ⟨w,e⟩ := upper h (fun i : Bool => if i then a else b)
  exact ⟨w,e true,e false⟩

theorem covers (t : SimplexCategoryᵒᵖ) (x : K.obj t) :
    ∃ W : Window K, x ∈ W.val.obj t := by
  let a : Cell K := ⟨t.unop.len,x⟩
  obtain ⟨W,e⟩ := prescribed h _ (Set.countable_singleton a)
  exact ⟨W,e a rfl⟩

theorem union_eq : (⨆ W : Window K, W.val) = ⊤ := by
  apply top_unique
  intro t x _
  rw [Subpresheaf.iSup_obj]
  exact Set.mem_iUnion.mpr (covers h t x)

end GLCFoundations.Neighborhood
