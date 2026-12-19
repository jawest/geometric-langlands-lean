import GLCRungsFan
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

open ChartColimit (Normal)

theorem fan_hull (A : Finset (Cell K)) (c : EndCap (hull A).ι) :
    ∃ B : Finset (Cell K), hull B = fan c := by
  let w (a : A) : Cell K :=
    ⟨a.val.1+1,c.add (n:=a.val.1) ⟨a.val.2,member _ a.property⟩⟩
  let B := (Set.finite_range w).toFinset
  have hw (a : A) : w a ∈ B := (Set.Finite.mem_toFinset (Set.finite_range w)).mpr (Set.mem_range_self _)
  refine ⟨B,le_antisymm (hull_le ?_) ?_⟩
  · intro a h
    obtain ⟨b,rfl⟩ := (Set.Finite.mem_toFinset (Set.finite_range w)).mp h
    exact put c _
  rintro t _ ⟨m,⟨_,a,g,rfl⟩,f,rfl⟩
  apply (hull B).map f.op
  let z : (hull A : SSet) _⦋a.val.1⦌ := ⟨_,member _ a.property⟩
  change c.add ((hull A : SSet).map g.op z) ∈ _
  rw [c.pull]
  exact (hull B).map _ (member _ (hw a))

theorem vertex (h : FiniteCones K) : Nonempty (K _⦋0⦌) :=
  ⟨(h (finite_hull (∅ : Finset (Cell K))) (hull ∅).ι).some.top⟩

/-- One simultaneous enlargement for any finite list of generators.
Only the projection of the finite window is coned in K. -/
theorem enlarge (h : FiniteCones K) (A : Finset (Cell (colored K))) :
    ∃ B : Finset (Cell (colored K)), hull A ≤ hull B ∧
      ∃ c : EndCap (𝟙 (hull B : SSet)), Normal c := by
  let v : Cell (colored K) := ⟨0,(blank K).app _ (vertex h).some⟩
  let D := insert v A
  let y : (hull D : SSet) _⦋0⦌ := ⟨_,member v (Finset.mem_insert_self _ _)⟩
  obtain ⟨r,hr⟩ := fresh D
  obtain ⟨c⟩ := h (finite_hull D) ((hull D).ι ≫ forget K)
  let b := paint c r
  have e : b.top ∉ (hull D).obj _ := fun t => (lt_irrefl r) (hr (n:=0) ⟨_,t⟩ 0)
  obtain ⟨B,q⟩ := fan_hull D b
  refine ⟨B,?_⟩
  rw [q]
  exact ⟨(hull_mono (Finset.subset_insert _ _)).trans (sub_fan b),close b e y,normal b e y⟩

theorem exhaust (h : FiniteCones K) (q : Countable (Core K)) :
    ∃ T : Tower (colored K), (∀ i, Finite (Core (T.dom i : SSet))) ∧
      ∃ c : ∀ i, EndCap (𝟙 (T.dom i : SSet)), ∀ i, Normal (c i) := by
  letI := count q
  letI : Nonempty (Cell (colored K)) := ⟨⟨0,(blank K).app _ (vertex h).some⟩⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat (Cell (colored K))
  choose b s p using enlarge h
  let r : ℕ → Finset (Cell (colored K)) :=
    Nat.rec (b {f 0}) (fun i A => b (insert (f (i+1)) A))
  have step (i) : hull (r i) ≤ hull (r (i+1)) :=
    (hull_mono (Finset.subset_insert _ _)).trans (s _)
  have hit (i) : (f i).2 ∈ (hull (r i)).obj (op ⦋(f i).1⦌) := by
    cases i with
    | zero => exact s {f 0} _ (member _ (Finset.mem_singleton_self _))
    | succ i => exact s (insert (f (i+1)) (r i)) _ (member _ (Finset.mem_insert_self _ _))
  let T : Tower (colored K) := {
    dom i := hull (r i)
    mono := monotone_nat_of_le_succ step
    exhaust := by
      intro t x
      obtain ⟨i,a⟩ := hf ⟨t.unop.len,x⟩
      have w := hit i
      rw [a] at w
      exact ⟨i,w⟩ }
  have g (i) : ∃ c : EndCap (𝟙 (T.dom i : SSet)), Normal c := by
    cases i with
    | zero => exact p _
    | succ i => exact p _
  exact ⟨T,fun i => finite_hull _,fun i => (g i).choose,fun i => (g i).choose_spec⟩

end GLCFoundations.Rungs
