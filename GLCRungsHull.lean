import GLCStairsTest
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

abbrev Cell (K : SSet.{u+1}) := Σ n, K _⦋n⦌
abbrev Core (K : SSet.{u+1}) := Σ n, K.nonDegenerate n

/-- Filteredness in terms of coherent finite diagrams of every dimension.
Includes the empty diagram. -/
def FiniteCones (K : SSet.{u+1}) : Prop :=
  ∀ {L : SSet.{u+1}}, Finite (Core L) → ∀ f : L ⟶ K, Nonempty (EndCap f)

theorem operators (n m : ℕ) : Finite (⦋n⦌ ⟶ ⦋m⦌) :=
  Finite.of_injective (fun f : ⦋n⦌ ⟶ ⦋m⦌ => f.toOrderHom.toFun)
    (fun _ _ h => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ h))

theorem cells_count (h : Countable (Core K)) (m : ℕ) : Countable (K _⦋m⦌) := by
  letI := h
  letI := operators
  apply Function.Surjective.countable (f:=fun z : Σ a : Core K, (⦋m⦌ ⟶ ⦋a.1⦌) => K.map z.2.op z.1.2.val)
  intro x
  obtain ⟨l,f,_,y,rfl⟩ := K.exists_nonDegenerate x
  exact ⟨⟨⟨l,y⟩,f⟩,rfl⟩

def hull (A : Finset (Cell K)) : K.Subcomplex where
  obj t x := ∃ a : A, ∃ f : ⦋t.unop.len⦌ ⟶ ⦋a.val.1⦌, K.map f.op a.val.2 = x
  map θ _ h := by
    obtain ⟨a,f,rfl⟩ := h
    exact ⟨a,Right.arr θ.unop ≫ f,FunctorToTypes.map_comp_apply _ _ _ _⟩

theorem member {A : Finset (Cell K)} (a : Cell K) (h : a ∈ A) :
    a.2 ∈ (hull A).obj (op ⦋a.1⦌) :=
  ⟨⟨a,h⟩,𝟙 _,by rw [op_id];exact FunctorToTypes.map_id_apply K a.2⟩

theorem hull_le {A : Finset (Cell K)} {L : K.Subcomplex}
    (h : ∀ a ∈ A, a.2 ∈ L.obj (op ⦋a.1⦌)) : hull A ≤ L := by
  rintro t _ ⟨a,f,rfl⟩
  exact L.map f.op (h _ a.property)

theorem hull_mono : Monotone (hull (K:=K)) :=
  fun _ _ h => hull_le (fun a e => member a (h e))

theorem finite_hull (A : Finset (Cell K)) : Finite (Core (hull A : SSet)) := by
  letI := operators
  letI atDegree (m : ℕ) : Finite ((hull A : SSet) _⦋m⦌) := by
    apply Finite.of_surjective (fun z : Σ a : A, (⦋m⦌ ⟶ ⦋a.val.1⦌) =>
      (⟨K.map z.2.op z.1.val.2,⟨z.1,z.2,rfl⟩⟩ : (hull A : SSet) _⦋m⦌))
    rintro ⟨_,a,f,rfl⟩
    exact ⟨⟨a,f⟩,rfl⟩
  obtain ⟨b,h⟩ := Finite.exists_le (fun a : A => a.val.1)
  have bound (a : Core (hull A : SSet)) : a.1 ≤ b := by
    obtain ⟨⟨x,hx⟩,f,e⟩ := a.2.val.property
    by_contra! w
    exact a.2.property ⟨x.1,lt_of_le_of_lt (h ⟨x,hx⟩) w,f,⟨x.2,member x hx⟩,Subtype.ext e⟩
  exact Finite.of_surjective (fun z : Σ i : Fin (b+1), (hull A : SSet).nonDegenerate i.val =>
    (⟨_,z.2⟩ : Core (hull A : SSet))) (fun a => ⟨⟨⟨a.1,Nat.lt_succ_of_le (bound a)⟩,a.2⟩,rfl⟩)

end GLCFoundations.Rungs
