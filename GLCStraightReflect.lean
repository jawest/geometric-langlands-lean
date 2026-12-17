import GLCStraightPull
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

/-- Data on the two strict sequences, with the section of each projection
connected to the next section by a prescribed path above the step. -/
structure Replacement (D E : ℕ ⥤ SSet.{u}) where
  p : E ⟶ D
  node : ∀ i, D.obj i ⟶ E.obj i
  section_eq : ∀ i, node i ≫ p.app i = 𝟙 _
  slide : ∀ i, D.obj i ⊗ I ⟶ E.obj (i+1)
  start : ∀ i, endpoint _ 0 ≫ slide i = node i ≫ step E i
  stop : ∀ i, endpoint _ 1 ≫ slide i = step D i ≫ node (i+1)
  over : ∀ i, slide i ≫ p.app (i+1) = fst _ ≫ step D i
  lift : ∀ i, ∀ {K L : SSet.{u}} (b : K ⟶ L) [Mono b], HasLiftingProperty b (p.app i)
  mono : ∀ i, Mono (step E i)

namespace Replacement
variable (R : Replacement D E) (H : P ⊗ I ⟶ families E Y)
  (a : Fin 2 → (P ⟶ families D Y))
  (e : ∀ j, endpoint _ j ≫ H = a j ≫ pull R.p Y)

abbrev trial (i) := watch H i ≫ Spaces.restrict (R.node i) Y
abbrev correction (i) := vary (leg H (i+1)) (R.slide i)

theorem correction_start (i) :
    endpoint _ 0 ≫ R.correction H i = endpoint _ 1 ≫ R.trial H i := by
  rw [correction,vary_end,R.start,trial,← Category.assoc,seam]
  simp only [leg,Category.assoc,tower,restrict_comp]

include e in
theorem trial_end (i) (j : Fin 2) : turn P j ≫ R.trial H i = watch (a j) i := by
  rw [turn,trial,← Category.assoc,← watch_pre,e,watch_pull,Category.assoc,
    restrict_comp,R.section_eq]
  apply read_inj
  rw [read_restrict]
  rfl

include e in
theorem correction_fixed (i) (j : Fin 2) :
    turn P j ≫ R.correction H i = fst P ≫ endpoint P j ≫ endpoint _ 1 ≫ R.trial H i := by
  rw [turn,correction,vary_pre,← leg_pre,e,leg_pull,vary_post,R.over,vary_constant,
    ← R.correction_start,correction,vary_end,R.start,← Category.assoc (endpoint P j),
    ← leg_pre,e,leg_pull]
  simp only [Category.assoc,restrict_comp,step,R.p.naturality]
  rw [← Category.assoc (R.node i),R.section_eq,Category.id_comp]

include e in
theorem reflect_aux [SSet.KanComplex Y] : Hom (a 0) (a 1) := by
  have w (i : ℕ) := by
    letI := internal_kan (D.obj i) Y
    exact adjust (R.trial H i) (R.correction H i) (R.correction_start H i)
      (R.correction_fixed H a e i)
  choose g hg l u using w
  have sew (i) : endpoint _ 1 ≫ g i = (endpoint _ 0 ≫ g (i+1)) ≫ tower D Y i := by
    rw [u,l,correction,vary_end,R.stop,trial]
    simp only [leg,Category.assoc,tower,restrict_comp]
  have endpt (j : Fin 2) : endpoint _ j ≫ pack (Z := fun i => maps (D.obj i) Y)
      (tower D Y) g sew = a j := by
    apply family_ext
    intro i
    rw [watch_pre,watch_pack]
    exact (hg i j).trans (R.trial_end H a e i j)
  exact ⟨_,endpt 0,endpt 1⟩

theorem reflect [SSet.KanComplex Y] {a b : P ⟶ families D Y}
    (h : Hom (a ≫ pull R.p Y) (b ≫ pull R.p Y)) : Hom a b := by
  obtain ⟨G,g0,g1⟩ := h
  exact R.reflect_aux G (Fin.cases a (fun _ => b)) (fun j => by
    fin_cases j
    · exact g0
    exact g1)

end Replacement

end GLCFoundations.Spaces.Straight
