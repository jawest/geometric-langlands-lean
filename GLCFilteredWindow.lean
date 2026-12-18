import GLCFilteredCoverage
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J]
variable {X Y A B : Ch k} {D : J ⥤ Ch k} {t : Cocone D}
open Simplicial Opposite SimplicialCategory
open CoherentNerve CoherentNerve.Cocones
variable {n m : ℕ}

open FieldStages.Weights.Telescope.Idem

abbrev Ar (J : Type u) [SmallCategory J] := Σ i j : J, i ⟶ j
abbrev label {i j : J} (f : i ⟶ j) : Ar J := ⟨i,j,f⟩

/-- Even for parallel arrows the chosen legs commute simultaneously. -/
theorem to_common [IsFiltered J] (O : Finset J) (F : Finset (Ar J)) :
    ∃ b : J, ∃ g : ∀ i ∈ O, i ⟶ b, ∀ i j (a : i ∈ O) (b : j ∈ O) (f : i ⟶ j),
      label f ∈ F → f ≫ g j b = g i a := by
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨b,h⟩ := IsFiltered.sup_objs_exists O
    exact ⟨b,fun _ a => (h a).some,fun _ _ _ _ _ p => (Finset.not_mem_empty _ p).elim⟩
  | @insert e F _ ih =>
    rcases e with ⟨i,j,f⟩
    obtain ⟨b,g,h⟩ := ih
    have eq : ∃ c, ∃ t : b ⟶ c, ∀ a d, (f ≫ g j d) ≫ t = g i a ≫ t := by
      by_cases p : i ∈ O ∧ j ∈ O
      · exact ⟨_,IsFiltered.coeqHom (f ≫ g j p.2) (g i p.1),
          fun _ _ => IsFiltered.coeq_condition _ _⟩
      exact ⟨_,𝟙 b, fun a d => (p ⟨a,d⟩).elim⟩
    obtain ⟨c,t,q⟩ := eq
    refine ⟨c,fun i a => g i a ≫ t,?_⟩
    intro l m a d e u
    rw [← assoc]
    rcases Finset.mem_insert.mp u with z|z
    · cases z
      exact q a d
    rw [h _ _ a d e z]

def window (O : Finset J) (F : Finset (Ar J)) : (shape J).Subcomplex where
  obj _ := {x | (∀ i, x.down.obj i ∈ O) ∧ (∀ i j (f : i ⟶ j), label (x.down.map f) ∈ F)}
  map _ := fun _ h => ⟨fun _ => h.1 _,fun _ _ _ => h.2 _ _ _⟩

theorem window_cap [IsFiltered J] (O : Finset J) (F : Finset (Ar J)) :
    Nonempty (EndCap (window O F).ι) := by
  obtain ⟨b,g,h⟩ := to_common O F
  let p {n : ℕ} (x : (window O F : SSet) _⦋n⦌) : Patch J n :=
    ⟨x.val.down,b,fun i => g _ (x.property.1 i),
      fun i j f => h _ _ _ _ _ (x.property.2 i j f)⟩
  exact ⟨{
    top := vertex b
    add := fun x => ULift.up (p x).word
    head := fun x => ULift.ext _ _ (p x).first
    tail := fun x => ULift.ext _ _ (p x).tip_eq
    pull := fun f x => ULift.ext _ _ ((p x).pull_word f) }⟩

end GLCFoundations.FilteredField
