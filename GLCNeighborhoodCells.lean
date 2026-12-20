import GLCRayConeTest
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

theorem all_cells (q : Countable (Core K)) : Countable (Cell K) := by
  letI := Rungs.cells_count q
  unfold Cell
  infer_instance

theorem core_count (q : Countable (Cell K)) : Countable (Core K) := by
  letI each (i : ℕ) : Countable (K _⦋i⦌) :=
    Function.Injective.countable (f:=fun x : K _⦋i⦌ => (⟨i,x⟩ : Cell K))
      (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)
  unfold Core
  infer_instance

/-- Generate a subcomplex by cells of arbitrary dimensions. -/
def spanCells {I : Type (u+1)} (s : I → Cell K) : K.Subcomplex where
  obj t x := ∃ i : I, ∃ f : ⦋t.unop.len⦌ ⟶ ⦋(s i).1⦌, K.map f.op (s i).2 = x
  map θ _ h := by
    obtain ⟨i,f,rfl⟩ := h
    exact ⟨i,Right.arr θ.unop ≫ f,FunctorToTypes.map_comp_apply _ _ _ _⟩

theorem contains {I : Type (u+1)} (s : I → Cell K) (i : I) :
    (s i).2 ∈ (spanCells s).obj (op ⦋(s i).1⦌) :=
  ⟨i,𝟙 _,by rw [op_id];exact FunctorToTypes.map_id_apply K _⟩

theorem span_count {I : Type (u+1)} [Countable I] (s : I → Cell K) :
    Countable (Cell (spanCells s : SSet)) := by
  letI := Rungs.operators
  letI each (m : ℕ) : Countable ((spanCells s : SSet) _⦋m⦌) := by
    apply Function.Surjective.countable (f:=fun z : Σ i : I, (⦋m⦌ ⟶ ⦋(s i).1⦌) =>
      (⟨K.map z.2.op (s z.1).2,⟨z.1,z.2,rfl⟩⟩ : (spanCells s : SSet) _⦋m⦌))
    rintro ⟨_,i,f,rfl⟩
    exact ⟨⟨i,f⟩,rfl⟩
  unfold Cell
  infer_instance

/-- Membership in a subcomplex only needs checking on the core. -/
theorem lands (f : L ⟶ K) (h : ∀ a : Core L, f.app _ a.2.val ∈ A.obj (op ⦋a.1⦌))
    (t : SimplexCategoryᵒᵖ) (x : L.obj t) : f.app t x ∈ A.obj t := by
  obtain ⟨m,θ,_,y,e⟩ := L.exists_nonDegenerate (n:=t.unop.len) x
  rw [e]
  have w : f.app t (L.map θ.op y.val) = K.map θ.op (f.app _ y.val) :=
    congrFun (f.naturality θ.op) y.val
  rw [w]
  exact A.map θ.op (h ⟨m,y⟩)

def into (f : L ⟶ K) (h : ∀ t (x : L.obj t), f.app t x ∈ A.obj t) : L ⟶ (A : SSet) where
  app t x := ⟨f.app t x,h t x⟩
  naturality _ _ θ := funext fun x => Subtype.ext (congrFun (f.naturality θ) x)

/-- The only cone requests needed at a stage are indexed by finite
sets of its simplices, regardless of the universe of finite shapes. -/
theorem finite_image (q : Finite (Core L)) (f : L ⟶ K) :
    ∃ s : Finset (Cell K), ∃ g : L ⟶ (hull s : SSet), g ≫ (hull s).ι = f := by
  let y : Core L → Cell K := fun a => ⟨a.1,f.app _ a.2.val⟩
  let s := (Set.finite_range y).toFinset
  have h (a : Core L) : f.app _ a.2.val ∈ (hull s).obj (op ⦋a.1⦌) :=
    Rungs.member (y a) ((Set.Finite.mem_toFinset (Set.finite_range y)).mpr (Set.mem_range_self _))
  exact ⟨s,into f (lands f h),rfl⟩

theorem map_count (q : Finite (Core L)) (b : Countable (Cell K)) : Countable (L ⟶ K) := by
  letI each := Rungs.cells_count (core_count b)
  apply Function.Injective.countable (f:=fun f : L ⟶ K => fun a : Core L => f.app (op ⦋a.1⦌) a.2.val)
  intro f g h
  apply NatTrans.ext
  funext t x
  obtain ⟨m,θ,_,y,e⟩ := L.exists_nonDegenerate (n:=t.unop.len) x
  rw [e]
  exact (congrFun (f.naturality θ.op) y.val).trans
    ((congrArg (K.map θ.op) (congrFun h ⟨m,y⟩)).trans (congrFun (g.naturality θ.op) y.val).symm)

end GLCFoundations.Neighborhood
