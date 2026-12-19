import GLCRungsHull
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.Rungs
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly Assembly.Union Tower
open FilteredField
open FieldStages.Weights.Telescope (naturals inclusion generator spine_ext assemble_gen)
variable {K S : SSet.{u+1}} {n m l : ℕ}

/-- An auxiliary label at each vertex. The forgetful map splits and
the labels can move without changing the simplex in K. -/
def colored (K : SSet.{u+1}) : SSet.{u+1} where
  obj t := K.obj t × (Fin (t.unop.len+1) → ℕ)
  map θ x := (K.map θ x.1,fun i => x.2 (θ.unop.toOrderHom i))
  map_id _ := funext fun x => Prod.ext (FunctorToTypes.map_id_apply K x.1) rfl
  map_comp _ _ := funext fun _ => Prod.ext (FunctorToTypes.map_comp_apply _ _ _ _) rfl

def forget (K : SSet.{u+1}) : colored K ⟶ K where
  app _ x := x.1
  naturality _ _ _ := rfl

def blank (K : SSet.{u+1}) : K ⟶ colored K where
  app _ x := (x,fun _ => 0)
  naturality _ _ _ := rfl

open PathExtension EndpointPath

def fade (K : SSet.{u+1}) : colored K ⊗ I ⟶ colored K where
  app _ x := (x.1.1,fun i => if x.2.down.toOrderHom i = 0 then 0 else x.1.2 i)
  naturality _ _ _ := rfl

theorem start (K : SSet.{u+1}) : endpoint _ 0 ≫ fade K = forget K ≫ blank K := rfl
theorem finish (K : SSet.{u+1}) : endpoint _ 1 ≫ fade K = 𝟙 _ := rfl

theorem count (h : Countable (Core K)) : Countable (Cell (colored K)) := by
  letI := cells_count h
  change Countable (Σ n, K _⦋n⦌ × (Fin (n+1) → ℕ))
  infer_instance

def stamp (f : Fin (n+1) → ℕ) (r : ℕ) : Fin (n+2) → ℕ := Fin.lastCases r f

theorem stamp_old (f : Fin (n+1) → ℕ) (r : ℕ) (i : Fin (n+1)) :
    stamp f r i.castSucc = f i := by simp [stamp]

theorem stamp_new (f : Fin (n+1) → ℕ) (r : ℕ) :
    stamp f r (Fin.last _) = r := by simp [stamp]

def Fresh (W : (colored K).Subcomplex) (r : ℕ) : Prop :=
  ∀ {n : ℕ} (a : (W : SSet) _⦋n⦌) i, a.val.2 i < r

theorem fresh (A : Finset (Cell (colored K))) : ∃ r, Fresh (hull A) r := by
  obtain ⟨b,h⟩ := Finite.exists_le
    (fun z : Σ a : A, Fin (a.val.1+1) => z.1.val.2.2 z.2)
  refine ⟨b+1,?_⟩
  rintro n ⟨_,a,f,rfl⟩ i
  exact Nat.lt_succ_of_le (h ⟨a,f.toOrderHom i⟩)

variable {W : (colored K).Subcomplex}

def paint (c : EndCap (W.ι ≫ forget K)) (r : ℕ) : EndCap W.ι where
  top := (c.top,fun _ => r)
  add a := (c.add a,stamp a.val.2 r)
  head a := Prod.ext (c.head a) (funext (stamp_old _ _))
  tail a := Prod.ext (c.tail a) (funext fun _ => stamp_new _ _)
  pull := by
    intro n m θ a
    refine Prod.ext (c.pull θ a) ?_
    funext i
    change stamp (n:=m) (fun j => a.val.2 (θ.toOrderHom j)) r i =
      stamp a.val.2 r ((Right.extend θ).toOrderHom i)
    induction i using Fin.lastCases <;> simp only [Right.extend_old,Right.extend_tip,stamp_old,stamp_new]
    exact (stamp_new _ _).trans (stamp_new _ _).symm

end GLCFoundations.Rungs
