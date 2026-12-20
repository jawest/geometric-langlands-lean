import GLCDirectFinalCap
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 700000
noncomputable section
universe u
namespace GLCFoundations.DirectFinal
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly
open CoherentNerve.Span (reverse clock)
open EndpointPath (I hold)
open PathExtension (endpoint)
open FiniteSubcomplex.Envelope
open FilteredField
variable {K S T E : SSet.{u+1}} {A : T.Subcomplex} {B U V W : K.Subcomplex}
  {p : E ⟶ K} {t s : SimplexCategoryᵒᵖ}
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] (f : P →o Q)

def old : (reverse (shape Q)).Subcomplex where
  obj _ z := ∀ i, ∃ j, f j = z.down.obj i
  map φ _ h i := h ((Span.turn (Right.arr φ.unop)).toOrderHom i)

def region (q : Q) : (reverse (shape Q)).Subcomplex where
  obj _ z := ∀ i, z.down.obj i ≤ q
  map φ _ h i := h ((Span.turn (Right.arr φ.unop)).toOrderHom i)

def press (q : Q) (x : (region q).obj t) (a : I.{u+1}.obj t) :
    ComposableArrows Q t.unop.len where
  obj i := if a.down.toOrderHom i.rev = 0 then q else x.val.down.obj i
  map {i j} l := homOfLE (by
    have b := a.down.toOrderHom.monotone (Fin.rev_le_rev.mpr (leOfHom l))
    split <;> split
    · exact le_rfl
    · rename_i u v
      exact (v (le_antisymm (b.trans u.le) (Fin.zero_le _))).elim
    · exact x.property _
    exact leOfHom (x.val.down.map l))

def push (q : Q) : (region q : SSet) ⊗ I ⟶ (region q : SSet) where
  app t z := ⟨ULift.up (press q z.1 z.2),fun i => by
    change (if _ then q else _) ≤ q
    split
    · exact le_rfl
    exact z.1.property _⟩
  naturality := by
    intro a b φ
    funext z
    refine Subtype.ext (ULift.ext _ _ (ComposableArrows.ext (fun i => ?_) (fun _ _ => Subsingleton.elim _ _)))
    let g := Right.arr φ.unop
    change (if z.2.down.toOrderHom (g.toOrderHom i.rev) = 0 then _ else _) =
      (if z.2.down.toOrderHom ((g.toOrderHom i.rev).rev.rev) = 0 then _ else _)
    rw [Fin.rev_rev]
    rfl

theorem local_good (j : P) : Good (old f) (region (f j)) := by
  apply contracted (push (f j))
  · intro t x i
    refine ⟨j,?_⟩
    change f j = if (0 : Fin 2) = 0 then f j else x.val.down.obj i
    rw [if_pos rfl]
  · intro t x
    refine Subtype.ext (ULift.ext _ _ (ComposableArrows.ext (fun i => ?_) (fun _ _ => Subsingleton.elim _ _)))
    change (if (1 : Fin 2) = 0 then f j else x.val.down.obj i) = x.val.down.obj i
    rw [if_neg (by decide : (1 : Fin 2) ≠ 0)]
  intro t x a h i
  change ∃ p, f p = if a.down.toOrderHom i.rev = 0 then f j else x.val.down.obj i
  split
  · exact ⟨j,rfl⟩
  exact h i

variable [IsFiltered P] (h : ∀ q, ∃ p, q ≤ f p)
include h in
theorem nextBound (s : Finset Q) (g : ∀ r ⊂ s, P) :
    ∃ b : P, (∀ q ∈ s, q ≤ f b) ∧ ∀ r (m : r ⊂ s), g r m ≤ b := by
  haveI : Finite {r : Finset Q // r ⊂ s} := by
    apply Finite.of_injective (fun r : {r : Finset Q // r ⊂ s} =>
      (⟨r.val,Finset.mem_powerset.mpr r.property.1⟩ : ↥s.powerset))
    exact fun _ _ l => Subtype.ext (congrArg (fun x : ↥s.powerset => x.val) l)
  letI := Fintype.ofFinite {r : Finset Q // r ⊂ s}
  let a := fun x : Q => (h x).choose
  let v := fun r : {r : Finset Q // r ⊂ s} => g r.val r.property
  obtain ⟨b,m⟩ := IsFiltered.sup_objs_exists (s.image a ∪ Finset.univ.image v)
  refine ⟨b,fun q i => (h q).choose_spec.trans (f.monotone (leOfHom
    (m (Finset.mem_union_left _ (Finset.mem_image_of_mem a i))).some)),fun r l => ?_⟩
  exact leOfHom (m (Finset.mem_union_right _
    (Finset.mem_image_of_mem v (Finset.mem_univ ⟨r,l⟩)))).some

def select (h : ∀ q, ∃ p, q ≤ f p) :=
  Finset.strongInduction (p:=fun _ : Finset Q => P) fun s g => (nextBound f h s g).choose

include h in
/-- Exhaust by principal charts. A finite batch controls every sub-batch,
    so the union over the entire index follows from the chain lemma. -/
theorem full : Good (old f) ⊤ := by
  let b := select f h
  have spec (s : Finset Q) : (∀ q ∈ s, q ≤ f (b s)) ∧ ∀ r ⊂ s, b r ≤ b s := by
    have e : b s = (nextBound f h s (fun r _ => b r)).choose :=
      Finset.strongInduction_eq (p:=fun _ : Finset Q => P) (fun s g => (nextBound f h s g).choose) s
    rw [e]
    exact (nextBound f h s (fun r _ => b r)).choose_spec
  let F := fun s => region (f (b s))
  have m : Monotone F := by
    intro s r l
    by_cases e : s = r
    · rw [e]
    intro t z i j
    exact (i j).trans (f.monotone ((spec r).2 _ (lt_of_le_of_ne l e)))
  have top : (⨆ s, F s) = ⊤ := by
    apply top_unique
    intro t z _
    let a := z.down.obj (Fin.last t.unop.len)
    apply (le_iSup F {a}) t
    intro i
    exact (leOfHom (z.down.map (homOfLE (Fin.le_last i)))).trans
      ((spec {a}).1 a (Finset.mem_singleton_self _))
  rw [← top]
  intro E p hp T A w
  exact ApexFill.finiteUnion (Good (old f)) (chain _) F m (fun s => local_good f (b s)) hp w

end GLCFoundations.DirectFinal
