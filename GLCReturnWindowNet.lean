import GLCReturnWindowBuild
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 700000
noncomputable section
universe u
namespace GLCFoundations.ReturnWindow
open scoped Classical
open Ladder (ArrowCode tag)
open Ladder.Window (nodes src dst)
open CoherentNerve CoherentNerve.Cocones FilteredField
open CommaFinal (act)
open Cylinder (Witness)
variable {J : Type u} [SmallCategory J] {o : J} {S T : SSet.{u+1}}

variable {P : ∀ i : J, (o ⟶ i) → Prop} [IsFiltered J] (h : Extendible P)
    {r s t : Batch J}

theorem includes (e : r < s) : (build h r).apex ∈ nodes (build h s).arrows :=
  src _ (f:=𝟙 (build h r).apex) ((spec h s).2 r e (Finset.mem_insert_self _ _))

theorem tracks (e : r < s) {i} (a : i ∈ nodes (build h r).arrows) :
    tag ((build h r).toApex i a) ∈ (build h s).arrows :=
  (spec h s).2 r e (Finset.mem_insert_of_mem
    ((Set.Finite.mem_toFinset _).mpr ⟨⟨i,a⟩,rfl⟩))

abbrev point (s : Batch J) := (build h s).apex
abbrev leg (s : Batch J) : o ⟶ point h s := (build h s).toApex o (build h s).root

def step (e : r ≤ s) : point h r ⟶ point h s :=
  if l : r = s then eqToHom (congrArg (point h) l)
  else (build h s).toApex _ (includes h (lt_of_le_of_ne e l))

theorem strictStep (e : r < s) :
    step h e.le = (build h s).toApex _ (includes h e) := dif_neg e.ne

theorem unit (r : Batch J) : step h (le_refl r) = 𝟙 _ := by simp [step]

theorem compose (a : r ≤ s) (b : s ≤ t) :
    step h (a.trans b) = step h a ≫ step h b := by
  rcases a.eq_or_lt with e|p
  · subst s;rw [unit,id_comp]
  rcases b.eq_or_lt with e|q
  · subst t;rw [unit,comp_id]
  rw [strictStep h (p.trans q),strictStep h p,strictStep h q]
  exact ((build h t).commute _ (tracks h q (includes h p))).symm

def net : Batch J ⥤ J where
  obj := point h
  map f := step h (leOfHom f)
  map_id r := unit h r
  map_comp f g := compose h (leOfHom f) (leOfHom g)

theorem agree (e : r ≤ s) : leg h r ≫ (net h).map (homOfLE e) = leg h s := by
  change leg h r ≫ step h e = leg h s
  rcases e.eq_or_lt with e|p
  · subst r;rw [unit,comp_id]
  rw [strictStep h p]
  exact (build h s).commute _ (tracks h p (build h r).root)

theorem member (s : Batch J) (f : ArrowCode J) (n : ℕ) (e : (f,n) ∈ s) :
    f ∈ (build h s).arrows := (spec h s).1 (Finset.mem_image.mpr ⟨(f,n),e,rfl⟩)

/-- Fresh copies let a batch include two arrows into its own tip at a
strictly later index, even when the original category is finite. -/
theorem equalize (s : Batch J) {i : J} (f g : i ⟶ (net h).obj s) :
    ∃ t : Batch J, ∃ e : s < t, f ≫ (net h).map (homOfLE e.le) =
      g ≫ (net h).map (homOfLE e.le) := by
  let n := s.sup Prod.snd + 1
  let t := insert (tag f,n) (insert (tag g,n) s)
  have l : s < t := by
    refine lt_of_le_of_ne ((Finset.subset_insert (tag g,n) s).trans
      (Finset.subset_insert (tag f,n) _)) ?_
    intro e
    have a : (tag f,n) ∈ s := (congrArg (fun z => (tag f,n) ∈ z) e).mpr (Finset.mem_insert_self _ _)
    exact Nat.not_succ_le_self _ (Finset.le_sup (f:=Prod.snd) a)
  refine ⟨t,l,?_⟩
  change f ≫ step h l.le = g ≫ step h l.le
  rw [strictStep h l]
  exact ((build h t).commute f (member h t _ n (Finset.mem_insert_self _ _))).trans
    ((build h t).commute g (member h t _ n
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))).symm

instance final : (net h).Final := by
  apply CategoryTheory.Functor.final_of_exists_of_isFiltered
  · intro i
    let s : Batch J := {(tag (𝟙 i),0)}
    exact ⟨s,⟨(build h s).toApex i (src _ (f:=𝟙 i)
      (member h s _ 0 (Finset.mem_singleton_self _)))⟩⟩
  intro i s f g
  obtain ⟨t,e,w⟩ := equalize h s f g
  exact ⟨t,homOfLE e.le,w⟩

end GLCFoundations.ReturnWindow
