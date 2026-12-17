import GLCStageColimit

/-! # Finite source factorization and equality at the union of the two supports -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v w
namespace GLCFoundations.FieldStages
open scoped Classical
variable {J : Type u} {C : Type v} [Category.{w} C]
variable {D : Type*} [Category D] {F : J → C} {q : Cofan F}
    [HasFiniteCoproducts C] (G : C ⥤ D)

theorem factor [Preadditive D] [PreservesColimitsOfShape (Discrete J) G]
    (h : IsColimit q) {A : D} (a : CoproductFiniteSupport J A) (f : A ⟶ G.obj q.pt) :
    ∃ s : Finset J, ∃ u : A ⟶ G.obj ((diagram F).obj s), u ≫ G.map ((union q).ι.app s) = f := by
  obtain ⟨s,g,e⟩ := a (image G q) (imageColimit G h) f
  refine ⟨s,∑ j : s, g j.val ≫ G.map (leg F s j),?_⟩
  rw [Preadditive.sum_comp,e]
  simp only [assoc,← G.map_comp,include_leg]
  exact Finset.sum_coe_sort s (fun j => g j ≫ G.map (q.inj j))

variable [HasZeroMorphisms C] (h : IsColimit q)

include h in
theorem mappedMono (s : Finset J) : Mono (G.map ((union q).ι.app s)) := by
  constructor
  intro A f g e
  have t := congrArg (fun m => m ≫ G.map (retract q h s)) e
  simpa only [assoc,← G.map_comp,split,G.map_id,comp_id] using t

include h in
theorem transition_mono {s t : Finset J} (a : s ⟶ t) : Mono ((diagram F).map a) := by
  haveI := mono q h s
  have e := (union q).w a
  exact mono_of_mono_fac e

omit [HasZeroMorphisms C] in
theorem agree {A : D} {s t : Finset J} (a : s ⟶ t)
    (f : A ⟶ G.obj ((diagram F).obj s)) :
    (f ≫ G.map ((diagram F).map a)) ≫ G.map ((union q).ι.app t) =
      f ≫ G.map ((union q).ι.app s) := by
  rw [assoc,← G.map_comp,(union q).w]

abbrev left (s t : Finset J) : s ⟶ s ∪ t := homOfLE Finset.subset_union_left
abbrev right (s t : Finset J) : t ⟶ s ∪ t := homOfLE Finset.subset_union_right

include h in
theorem eventual {A : D} {s t : Finset J} (f : A ⟶ G.obj ((diagram F).obj s))
    (g : A ⟶ G.obj ((diagram F).obj t)) :
    f ≫ G.map ((union q).ι.app s) = g ≫ G.map ((union q).ι.app t) ↔
      f ≫ G.map ((diagram F).map (left s t)) = g ≫ G.map ((diagram F).map (right s t)) := by
  letI := mappedMono G h (s ∪ t)
  rw [← cancel_mono (G.map ((union q).ι.app (s ∪ t))),agree,agree]

end GLCFoundations.FieldStages
