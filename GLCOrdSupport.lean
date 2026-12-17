import GLCTelTest

/-! A simplex of the ordinal nerve is a monotone string of natural numbers.
Its support determines a nondegenerate simplex. Enlarge the support by
adding the successor of the first vertex. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Ordinal
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly Cocones.Lifting
open SimplicialModule.Boundary
variable {n m l : ℕ} {s t : SimplexCategoryᵒᵖ} {S K E : SSet.{u}}

abbrev Word (t : SimplexCategoryᵒᵖ) := naturals.{u}.obj t
def startVal (x : Word t) := x.down.obj 0
def endVal (x : Word t) := x.down.obj (Fin.last _)
def width (x : Word t) := endVal x - startVal x
def nodes (x : Word t) : Finset ℕ := Finset.univ.image x.down.obj
def tile (x : Word t) := insert (startVal x + 1) (nodes x)

theorem mem_nodes (x : Word t) (a : ℕ) : a ∈ nodes x ↔ ∃ i, x.down.obj i = a := by
  simp [nodes]

theorem start_mem (x : Word t) : startVal x ∈ nodes x := (mem_nodes _ _).mpr ⟨0,rfl⟩
theorem end_mem (x : Word t) : endVal x ∈ nodes x := (mem_nodes _ _).mpr ⟨Fin.last _,rfl⟩
theorem contained (x : Word t) : nodes x ⊆ tile x := Finset.subset_insert _ _

theorem bounds {x : Word t} {a : ℕ} (h : a ∈ nodes x) :
    startVal x ≤ a ∧ a ≤ endVal x := by
  obtain ⟨i,rfl⟩ := (mem_nodes _ _).mp h
  exact ⟨leOfHom (x.down.map (homOfLE (Fin.zero_le i))),
    leOfHom (x.down.map (homOfLE (Fin.le_last i)))⟩

theorem tile_bounds {x : Word t} {a : ℕ} (h : a ∈ tile x) :
    startVal x ≤ a ∧ a ≤ max (startVal x+1) (endVal x) := by
  rcases Finset.mem_insert.mp h with e|e
  · omega
  have := bounds e
  omega

/-- Supports used in a partial lift are closed under adding the vertex
one step after the minimum and taking arbitrary faces or degeneracies. -/
def Closed (D : naturals.{u}.Subcomplex) :=
  ∀ {s t} {x : Word s}, x ∈ D.obj s → ∀ {y : Word t}, nodes y ⊆ tile x → y ∈ D.obj t

theorem narrow (x : Word t) : (∃ b, inclusion.app t b = x) ↔ width x ≤ 1 := by
  refine (range_iff (n := t.unop.len) x).trans ?_
  constructor
  · intro h
    have e : endVal x ≤ startVal x + 1 := h (Fin.last _)
    unfold width
    omega
  intro h i
  have e := (bounds (x := x) ((mem_nodes _ _).mpr ⟨i,rfl⟩)).2
  change _ ≤ startVal x + 1
  unfold width at h
  omega

theorem spine_closed : Closed (Subpresheaf.range inclusion.{u}) := by
  intro s t x h y e
  have w := (narrow x).mp h
  apply (narrow y).mpr
  have b := tile_bounds (x := x) (e (start_mem y))
  have c := tile_bounds (x := x) (e (end_mem y))
  unfold width at *
  omega

theorem monotone_nodes (x : Word t) (φ : t ⟶ s) :
    nodes (naturals.map φ x) ⊆ nodes x := by
  intro a ha
  obtain ⟨i,rfl⟩ := (mem_nodes _ _).mp ha
  exact (mem_nodes _ _).mpr ⟨φ.unop.toOrderHom i,rfl⟩

theorem exists_sorted (x : Word.{u} t) (h : 1 < width x) :
    ∃ (n : ℕ) (y : naturals.{u} _⦋n+2⦌) (i : Fin (n+3)),
      StrictMono y.down.obj ∧ nodes y = tile x ∧ y.down.obj i = startVal x + 1 ∧
      0 < i ∧ i < Fin.last (n+2) := by
  let A := tile x
  have m : startVal x ∈ A := contained _ (start_mem x)
  have r : endVal x ∈ A := contained _ (end_mem x)
  have k : startVal x+1 ∈ A := Finset.mem_insert_self _ _
  have e : startVal x+1 < endVal x := by unfold width at h;omega
  have size : 3 ≤ A.card := by
    have z : ({startVal x,startVal x+1,endVal x} : Finset ℕ) ⊆ A := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨m,k,r⟩
    have d := Finset.card_le_card z
    simpa [show startVal x ≠ endVal x by omega,e.ne] using d
  let n := A.card - 3
  have hn : A.card = n + 3 := by unfold n;omega
  let f := A.orderEmbOfFin hn
  have sur (a) (ha : a ∈ A) : ∃ j, f j = a := by
    exact (show a ∈ Set.range f by rw [Finset.range_orderEmbOfFin];exact ha)
  obtain ⟨i,hi⟩ := sur _ k
  obtain ⟨l,hl⟩ := sur _ m
  obtain ⟨j,hj⟩ := sur _ r
  have low : l < i := f.lt_iff_lt.mp (by rw [hl,hi];omega)
  have high : i < j := f.lt_iff_lt.mp (by rw [hi,hj];exact e)
  let y : ComposableArrows ℕ (n+2) := {
    obj := f
    map g := homOfLE (f.monotone (leOfHom g))
    map_id _ := Subsingleton.elim _ _
    map_comp _ _ := Subsingleton.elim _ _ }
  refine ⟨n,ULift.up y,i,f.strictMono,?_,hi,(Fin.zero_le _).trans_lt low,high.trans_le (Fin.le_last _)⟩
  ext a
  rw [mem_nodes]
  exact ⟨fun ⟨j,hj⟩ => hj ▸ A.orderEmbOfFin_mem hn j,sur a⟩

end GLCFoundations.FieldStages.Weights.Telescope.Ordinal
