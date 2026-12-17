import GLCStraightReflect
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Straight
open CoherentNerve.Span (clock)
open EndpointPath (I run transpose run_pre run_transpose run_eval run_injective)
open PathExtension (endpoint)
open scoped Classical SSet.modelCategoryQuillen
variable {X Y P Q : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}
variable {Z : ℕ → SSet.{u}} {r : ∀ i, Z (i+1) ⟶ Z i}
variable {D E : ℕ ⥤ SSet.{u}} {c : Cocone D}
variable {q : Cocone E}

namespace Replacement
variable (R : Replacement D E)

theorem shrink (i) : ∃ d : E.obj i ⊗ I ⟶ E.obj i,
    endpoint _ 0 ≫ d = R.p.app i ≫ R.node i ∧ endpoint _ 1 ≫ d = 𝟙 _ ∧
    d ≫ R.p.app i = fst _ ≫ R.p.app i := by
  let a : Fin 2 → (E.obj i ⟶ E.obj i) := Fin.cases (R.p.app i ≫ R.node i) (fun _ => 𝟙 _)
  have e : ends a ≫ R.p.app i = (Rim (E.obj i)).ι ≫ fst _ ≫ R.p.app i := by
    apply side_ext
    intro j
    rw [← Category.assoc,side_ends]
    fin_cases j
    · change (R.p.app i ≫ R.node i) ≫ R.p.app i = R.p.app i
      rw [Category.assoc,R.section_eq,Category.comp_id]
    rfl
  have sq : CommSq (ends a) (Rim (E.obj i)).ι (R.p.app i) (fst _ ≫ R.p.app i) := ⟨e⟩
  letI := R.lift i (Rim (E.obj i)).ι
  have h (j) : endpoint _ j ≫ sq.lift = a j :=
    (congrArg (fun z => side (E.obj i) j ≫ z) sq.fac_left).trans (side_ends a j)
  exact ⟨_,h 0,h 1,sq.fac_right⟩

def deform (i) := (R.shrink i).choose

theorem tile (i) : ∃ w : (E.obj i ⊗ I) ⊗ I ⟶ E.obj (i+1),
    turn _ 0 ≫ w = R.p.app i ▷ I ≫ R.slide i ∧
    turn _ 1 ≫ w = fst _ ≫ step E i ∧
    endpoint _ 0 ≫ w = R.deform i ≫ step E i ∧
    endpoint _ 1 ≫ w = step E i ▷ I ≫ R.deform (i+1) := by
  let a : Fin 2 → (E.obj i ⊗ I ⟶ E.obj (i+1)) :=
    Fin.cases (R.p.app i ▷ I ≫ R.slide i) (fun _ => fst _ ≫ step E i)
  let b : Fin 2 → (E.obj i ⊗ I ⟶ E.obj (i+1)) :=
    Fin.cases (R.deform i ≫ step E i) (fun _ => step E i ▷ I ≫ R.deform (i+1))
  have d (j) : endpoint _ 0 ≫ R.deform j = R.p.app j ≫ R.node j := (R.shrink j).choose_spec.1
  have l (j) : endpoint _ 1 ≫ R.deform j = 𝟙 _ := (R.shrink j).choose_spec.2.1
  have h (j) : R.deform j ≫ R.p.app j = fst _ ≫ R.p.app j := (R.shrink j).choose_spec.2.2
  have nat : step E i ≫ R.p.app (i+1) = R.p.app i ≫ step D i := R.p.naturality _
  obtain ⟨w,r,s⟩ := paste a b (by
    intro j k
    fin_cases j <;> fin_cases k
    · change R.p.app i ≫ endpoint _ 0 ≫ R.slide i = (endpoint _ 0 ≫ R.deform i) ≫ step E i
      rw [d,R.start,Category.assoc]
    · change R.p.app i ≫ endpoint _ 1 ≫ R.slide i = step E i ≫ endpoint _ 0 ≫ R.deform (i+1)
      rw [d,R.stop,← Category.assoc,← Category.assoc,nat]
    · change step E i = (endpoint _ 1 ≫ R.deform i) ≫ step E i
      rw [l,Category.id_comp]
    change step E i = step E i ≫ endpoint _ 1 ≫ R.deform (i+1)
    rw [l,Category.comp_id])
  let base := fst (E.obj i ⊗ I) ≫ fst _ ≫ R.p.app i ≫ step D i
  have e : w ≫ R.p.app (i+1) = (frame _).ι ≫ base := by
    apply frame_ext
    · intro j
      rw [← Category.assoc,r]
      fin_cases j
      · change (R.p.app i ▷ I ≫ R.slide i) ≫ _ = _
        rw [Category.assoc,R.over]
        rfl
      change (fst _ ≫ step E i) ≫ _ = _
      rw [Category.assoc,nat]
      rfl
    intro j
    rw [← Category.assoc,s]
    fin_cases j
    · change (R.deform i ≫ step E i) ≫ _ = _
      rw [Category.assoc,nat,← Category.assoc,h]
      rfl
    change (step E i ▷ I ≫ R.deform (i+1)) ≫ _ = _
    rw [Category.assoc,h,show step E i ▷ I ≫ fst _ ≫ R.p.app (i+1) =
      fst _ ≫ step E i ≫ R.p.app (i+1) from rfl,nat]
    rfl
  have sq : CommSq w (frame _).ι (R.p.app (i+1)) base := ⟨e⟩
  letI := R.lift (i+1) (frame (E.obj i)).ι
  have u (j) : turn _ j ≫ sq.lift = a j :=
    (congrArg (fun z => row (E.obj i) j ≫ z) sq.fac_left).trans (r j)
  have v (j) : endpoint _ j ≫ sq.lift = b j :=
    (congrArg (fun z => col (E.obj i) j ≫ z) sq.fac_left).trans (s j)
  exact ⟨_,u 0,u 1,v 0,v 1⟩
end Replacement

end GLCFoundations.Spaces.Straight
