import GLCNeighborhoodRequests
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

abbrev Wanted (A : K.Subcomplex) :=
  Cell (A : SSet) ⊕
    (Σ s : Finset (Cell (A : SSet)), Option (Cell (hull s : SSet))) ⊕
    (Σ v : Demand (A : SSet), Cell (Δ[v.dim+2] : SSet.{u+1}))

theorem wanted_count (q : Countable (Cell (A : SSet))) : Countable (Wanted A) := by
  letI := demands q
  letI each (s : Finset (Cell (A : SSet))) : Countable (Cell (hull s : SSet)) :=
    all_cells (@Finite.to_countable _ (Rungs.finite_hull s))
  letI std (n : ℕ) : Countable (Cell (Δ[n] : SSet.{u+1})) :=
    all_cells (@Finite.to_countable _ (SpaceBridge.simplex n))
  unfold Wanted
  infer_instance

variable [SSet.Quasicategory K] (h : FiniteCones K) (A : K.Subcomplex)

def cap (s : Finset (Cell (A : SSet))) : EndCap ((hull s).ι ≫ A.ι) :=
  (h (Rungs.finite_hull s) _).some

theorem solution (v : Demand (A : SSet)) :
    ∃ g : Δ[v.dim+2] ⟶ K, v.horn ≫ A.ι = Λ[v.dim+2,v.i].ι ≫ g :=
  SSet.Quasicategory.hornFilling v.left v.right (v.horn ≫ A.ι)

def mark : Wanted A → Cell K
  | .inl a => ⟨a.1,a.2.val⟩
  | .inr (.inl ⟨s,none⟩) => ⟨0,(cap h A s).top⟩
  | .inr (.inl ⟨s,some a⟩) => ⟨a.1+1,(cap h A s).add a.2⟩
  | .inr (.inr ⟨v,a⟩) => ⟨a.1,(solution A v).choose.app _ a.2⟩

/-- All old cells, whole chosen cones (including their tips even when
the sources are empty), and the full chosen fillers. -/
def nextStage := spanCells (mark h A)

theorem next_count (q : Countable (Cell (A : SSet))) :
    Countable (Cell (nextStage h A : SSet)) := by
  letI := wanted_count q
  exact span_count _

theorem increase : A ≤ nextStage h A :=
  fun t x e => contains (mark h A) (.inl ⟨t.unop.len,⟨x,e⟩⟩)

variable {A}

def inc (p : A ≤ B) : (A : SSet) ⟶ (B : SSet) :=
  into A.ι (fun t x => p t x.property)

theorem fill_in (p : nextStage h A ≤ B) (v : Demand (A : SSet)) :
    ∃ g : Δ[v.dim+2] ⟶ (B : SSet),
      v.horn ≫ inc ((increase h A).trans p) = Λ[v.dim+2,v.i].ι ≫ g := by
  let f := (solution A v).choose
  have j (t) (x : (Δ[v.dim+2] : SSet.{u+1}).obj t) : f.app t x ∈ B.obj t :=
    p t (contains (mark h A) (.inr (.inr ⟨v,⟨t.unop.len,x⟩⟩)))
  exact ⟨into f j,(cancel_mono B.ι).mp (solution A v).choose_spec⟩

theorem cone_in (p : nextStage h A ≤ B) (s : Finset (Cell (A : SSet))) :
    Nonempty (EndCap ((hull s).ι ≫ inc ((increase h A).trans p))) :=
  ⟨inside (f:=(hull s).ι ≫ inc ((increase h A).trans p)) (cap h A s)
    (p _ (contains (mark h A) (.inr (.inl ⟨s,none⟩))))
    (fun m x => p _ (contains (mark h A) (.inr (.inl ⟨s,some ⟨m,x⟩⟩))))⟩

end GLCFoundations.Neighborhood
