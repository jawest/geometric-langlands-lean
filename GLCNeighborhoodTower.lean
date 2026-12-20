import GLCNeighborhoodStep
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

/-- A countable union of countable subcomplexes is countable in all
dimensions together. The indexing type may live in another universe. -/
theorem sup_count {J : Type*} [Countable J] (a : J → K.Subcomplex)
    (q : ∀ i, Countable (Cell (a i : SSet))) :
    Countable (Cell ((⨆ i, a i : K.Subcomplex) : SSet)) := by
  letI := q
  let f (x : Σ i, Cell (a i : SSet)) : Cell ((⨆ i, a i : K.Subcomplex) : SSet) :=
    ⟨x.2.1,(inc (le_iSup a x.1)).app _ x.2.2⟩
  apply Function.Surjective.countable (f:=f)
  rintro ⟨n,⟨x,e⟩⟩
  rw [Subpresheaf.iSup_obj] at e
  obtain ⟨i,w⟩ := Set.mem_iUnion.mp e
  exact ⟨⟨i,⟨n,⟨x,w⟩⟩⟩,rfl⟩

/-- All simplices of a finite parameter map, including its degeneracies,
land in the same stage. -/
theorem stage (a : ℕ → K.Subcomplex) (p : Monotone a)
    (q : Finite (Core L)) (f : L ⟶ ((⨆ i, a i : K.Subcomplex) : SSet)) :
    ∃ i, ∃ g : L ⟶ (a i : SSet), g ≫ inc (le_iSup a i) = f := by
  have hit (z : Core L) : ∃ i, (f.app _ z.2.val).val ∈ (a i).obj (op ⦋z.1⦌) := by
    have t := (f.app (op ⦋z.1⦌) z.2.val).property
    exact Set.mem_iUnion.mp ((Set.ext_iff.mp (Subpresheaf.iSup_obj a _) _).mp t)
  choose c hc using hit
  obtain ⟨b,hb⟩ := Finite.exists_le c
  let r := f ≫ (⨆ i, a i : K.Subcomplex).ι
  have bound (z : Core L) : r.app _ z.2.val ∈ (a b).obj (op ⦋z.1⦌) :=
    p (hb z) _ (hc z)
  exact ⟨b,into r (lands r bound),(cancel_mono (⨆ i, a i : K.Subcomplex).ι).mp rfl⟩

variable [SSet.Quasicategory K] (h : FiniteCones K) (A : K.Subcomplex)

def tower : ℕ → K.Subcomplex
  | 0 => A
  | i+1 => nextStage h (tower i)

theorem grows : Monotone (tower h A) :=
  monotone_nat_of_le_succ (fun _ => increase _ _)

def close := ⨆ i, tower h A i

theorem extends_seed : A ≤ close h A := le_iSup (tower h A) 0

theorem close_count (q : Countable (Cell (A : SSet))) :
    Countable (Cell (close h A : SSet)) := by
  apply sup_count
  intro i
  induction i with
  | zero => exact q
  | succ i ih => exact next_count h _ ih

theorem close_quasi : SSet.Quasicategory (close h A : SSet) where
  hornFilling' n i f l r := by
    obtain ⟨j,g,e⟩ := stage (tower h A) (grows h A) (sub_simplex _) f
    have p : nextStage h (tower h A j) ≤ close h A := le_iSup (tower h A) (j+1)
    obtain ⟨z,hz⟩ := fill_in h p ⟨n,i,l,r,g⟩
    exact ⟨z,e.symm.trans hz⟩

theorem close_cones : FiniteCones (close h A : SSet) := by
  intro L q f
  obtain ⟨j,g,e⟩ := stage (tower h A) (grows h A) q f
  obtain ⟨s,b,w⟩ := finite_image q g
  have p : nextStage h (tower h A j) ≤ close h A := le_iSup (tower h A) (j+1)
  obtain ⟨c⟩ := cone_in h p s
  rw [← e,← w,assoc]
  exact ⟨along c b⟩

end GLCFoundations.Neighborhood
