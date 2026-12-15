import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Sort

/-!
# Pairing flags in a cube with one open face

Cube vertices are subsets of the coordinate type. A simplex is a flag,
and its support forgets repetitions. Pair a missing support with the
one obtained by inserting the chosen coordinate immediately after the
last vertex which lacks it. Minimize that last vertex first, then the
support, to ensure every other face is already available.
-/

set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Cube

variable {I : Type u}

/-- A support is a chain of subsets, with no choice of numbering. -/
def Flag (A : Set (Set I)) : Prop := ∀ x ∈ A, ∀ y ∈ A, x ⊆ y ∨ y ⊆ x

/-- The last member of a flag at which the chosen coordinate is absent. -/
def Last (k : I) (A : Set (Set I)) (p : Set I) : Prop :=
  p ∈ A ∧ k ∉ p ∧ ∀ x ∈ A, k ∉ x → x ⊆ p

/-- All upper faces and all lower faces other than the one at k. -/
def sides (k : I) : Set (Set (Set I)) :=
  {A | (∃ i, ∀ x ∈ A, i ∈ x) ∨ ∃ i, i ≠ k ∧ ∀ x ∈ A, i ∉ x}

/-- Supports in the domain are closed under restriction and pairing. -/
structure Domain (k : I) (D : Set (Set (Set I))) : Prop where
  base : sides k ⊆ D
  down : ∀ ⦃A B⦄, A ⊆ B → B ∈ D → A ∈ D
  pair : ∀ ⦃A p⦄, Last k A p → A ∈ D → insert (insert k p) A ∈ D

variable {k : I} {D : Set (Set (Set I))} {A : Set (Set I)} {p : Set I}

theorem sides_domain (k : I) : Domain k (sides k) where
  base := Set.Subset.rfl
  down := by
    rintro A B h (⟨i, hi⟩|⟨i,hik,hi⟩)
    · exact .inl ⟨i, fun x hx => hi x (h hx)⟩
    · exact .inr ⟨i,hik,fun x hx => hi x (h hx)⟩
  pair := by
    rintro A p hp (⟨i, hi⟩|⟨i,hik,hi⟩)
    · refine .inl ⟨i, ?_⟩
      rintro x (rfl|hx)
      · exact Or.inr (hi p hp.1)
      · exact hi x hx
    · refine .inr ⟨i,hik,?_⟩
      rintro x (rfl|hx)
      · exact fun h => Or.elim h hik (hi p hp.1)
      · exact hi x hx

private theorem last_exists [Finite I] (d : Domain k D) (hA : Flag A) (hn : A ∉ D) :
    ∃ p, Last k A p := by
  let L := {x ∈ A | k ∉ x}
  have hl : L.Nonempty := by
    by_contra h
    exact hn (d.base (.inl ⟨k, fun x hx => by
      by_contra hk
      exact h ⟨x,hx,hk⟩⟩))
  obtain ⟨p,⟨hp,hk⟩,hm⟩ := Set.Finite.exists_maximal_wrt id L (Set.toFinite L) hl
  refine ⟨p,hp,hk,fun x hx h => ?_⟩
  exact (hA x hx p hp).elim id (fun e => (show p = x from hm x ⟨hx,h⟩ e).ge)

private theorem flag_insert (hA : Flag A) (hp : Last k A p) :
    Flag (insert (insert k p) A) := by
  have aux (x) (hx : x ∈ A) : x ⊆ insert k p ∨ insert k p ⊆ x := by
    by_cases h : k ∈ x
    · have hpx := (hA p hp.1 x hx).resolve_right (fun e => hp.2.1 (e h))
      exact Or.inr (Set.insert_subset h hpx)
    · exact Or.inl ((hp.2.2 x hx h).trans (Set.subset_insert _ _))
  rintro x (rfl|hx) y (rfl|hy)
  · exact Or.inl Set.Subset.rfl
  · exact (aux y hy).symm
  · exact aux x hx
  · exact hA x hx y hy

/-- One attachment. The old supports inside the new simplex are
precisely those missing a vertex of A. The opposite vertex is insert k p. -/
structure Step (k : I) (D : Set (Set (Set I))) (A : Set (Set I)) (p : Set I) : Prop where
  last : Last k A p
  fresh : insert k p ∉ A
  flag : Flag (insert (insert k p) A)
  overlap : ∀ U ⊆ insert (insert k p) A, U ∈ D ↔ ¬ A ⊆ U

/-- Lexicographic minimality makes every face except the paired face old. -/
theorem next_step [Finite I] (d : Domain k D) (h : ∃ A, Flag A ∧ A ∉ D) :
    ∃ A p, Step k D A p := by
  let P := {p | ∃ A, Flag A ∧ A ∉ D ∧ Last k A p}
  have hP : P.Nonempty := by
    obtain ⟨A,ha,hn⟩ := h
    obtain ⟨p,hp⟩ := last_exists d ha hn
    exact ⟨p,A,ha,hn,hp⟩
  obtain ⟨p,hp,minp⟩ := Set.Finite.exists_minimal_wrt id P (Set.toFinite P) hP
  let L := {A | Flag A ∧ A ∉ D ∧ Last k A p}
  obtain ⟨A,⟨ha,hn,hl⟩,minA⟩ := Set.Finite.exists_minimal_wrt id L (Set.toFinite L) hp
  let q := insert k p
  have hq : k ∈ q := Set.mem_insert _ _
  have fresh : q ∉ A := by
    intro e
    let U := A \ {q}
    have hu : Last k U p := by
      refine ⟨⟨hl.1, ?_⟩,hl.2.1,fun x hx => hl.2.2 x hx.1⟩
      exact fun he => hl.2.1 ((show p = q from he).symm ▸ hq)
    have nu : U ∉ D := fun hU => hn (by
      have hh : insert q U = A := by
        unfold U
        rw [Set.insert_diff_singleton, Set.insert_eq_of_mem e]
      rw [← hh]
      exact d.pair hu hU)
    have he : A = U := minA U ⟨fun x hx y hy => ha x hx.1 y hy.1,nu,hu⟩ Set.diff_subset
    exact (show q ∈ U from he ▸ e).2 rfl
  have hf := flag_insert ha hl
  refine ⟨A,p,hl,fresh,hf,fun U hU => ⟨fun old sub => hn (d.down sub old), ?_⟩⟩
  intro hsub
  refine Classical.byContradiction fun new => ?_
  have hfU : Flag U := fun x hx y hy => hf x (hU hx) y (hU hy)
  obtain ⟨r,hr⟩ := last_exists d hfU new
  have hle (x) (hx : x ∈ U) (hk : k ∉ x) : x ⊆ p := by
    rcases hU hx with rfl|hA
    · exact (hk hq).elim
    · exact hl.2.2 x hA hk
  have he : p = r := minp r ⟨U,hfU,new,hr⟩ (hle r hr.1 hr.2.1)
  subst r
  let V := U \ {q}
  have hv : Last k V p :=
    ⟨⟨hr.1,fun he => hl.2.1 ((show p = q from he).symm ▸ hq)⟩,hr.2.1,
      fun x hx => hr.2.2 x hx.1⟩
  have nv : V ∉ D := fun old => new (d.down (B := insert q V) (by
    intro x hx
    by_cases hxq : x = q
    · exact Or.inl hxq
    · exact Or.inr ⟨hx,hxq⟩) (d.pair hv old))
  have he : A = V := minA V ⟨fun x hx y hy => hfU x hx.1 y hy.1,nv,hv⟩ (by
    intro x hx
    exact Or.resolve_left (hU hx.1) hx.2)
  exact hsub (he.subset.trans Set.diff_subset)

def adjoin (D : Set (Set (Set I))) (B : Set (Set I)) :=
  {U | U ∈ D ∨ U ⊆ B}

theorem Step.grow (st : Step k D A p) (d : Domain k D) :
    Domain k (adjoin D (insert (insert k p) A)) := by
  refine ⟨fun _ h => .inl (d.base h), ?_, ?_⟩
  · intro U V h hv
    exact Or.imp (d.down h) (h.trans ·) hv
  · intro U r hr hu
    by_cases hold : U ∈ D
    · exact Or.inl (d.pair hr hold)
    have sub := Or.resolve_left hu hold
    have ha : A ⊆ U := Classical.byContradiction fun h => hold ((st.overlap U sub).mpr h)
    have he : p = r := by
      apply Set.Subset.antisymm (hr.2.2 p (ha st.last.1) st.last.2.1)
      rcases sub hr.1 with e|h
      · exact (hr.2.1 ((show r = insert k p from e).symm ▸ Set.mem_insert k p)).elim
      · exact st.last.2.2 r h hr.2.1
    subst r
    exact Or.inr (Set.insert_subset (Set.mem_insert _ _) sub)

/-- Number a flag by increasing order, without repeating any vertex. -/
theorem enumerate [Finite I] (h : Flag A) {x y : Set I} (hx : x ∈ A) (hy : y ∈ A)
    (ne : x ≠ y) :
    ∃ n : ℕ, ∃ f : Fin (n+2) ↪o Set I, Set.range f = A := by
  classical
  letI : LinearOrder A := { (inferInstance : PartialOrder A) with
    le_total := fun a b => h a a.property b b.property
    toDecidableLE := Classical.decRel _ }
  letI := Fintype.ofFinite A
  have hh : 1 < Fintype.card A := Fintype.one_lt_card_iff.mpr
    ⟨⟨x,hx⟩,⟨y,hy⟩,fun he => ne (congrArg Subtype.val he)⟩
  let e := Fintype.orderIsoFinOfCardEq A (show Fintype.card A = Fintype.card A - 2 + 2 by omega)
  refine ⟨_, e.toOrderEmbedding.trans (OrderEmbedding.subtype _), Set.ext fun z => ?_⟩
  constructor
  · rintro ⟨i, rfl⟩
    exact (e i).property
  · intro hz
    obtain ⟨i,hi⟩ := e.surjective ⟨z,hz⟩
    exact ⟨i,congrArg Subtype.val hi⟩

end GLCFoundations.Cube
