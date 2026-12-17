import GLCStraightModel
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

open FieldStages.Weights FieldStages.Weights.Telescope SimplicialModule
open FieldStages.Weights.Telescope.Compact
variable {k : Type u} [Field k] {F : ℕ → Ch k} (f : ∀ i, F i ⟶ F (i+1))
  (A : Ch k)

/-- Recover the given track from the image of the identity test map. -/
def sample (b : Tracks D X) (i : ℕ) : D.obj i ⊗ I ⟶ X :=
  (D.obj i ◁ (λ_ I).inv) ≫ MonoidalClosed.uncurry
    (watch (MonoidalClosed.id X ≫ b.compare X) i)

theorem sample_eq (b : Tracks D X) (i : ℕ) : sample b i = b.atStep i := by
  rw [sample,watch_pre,Tracks.watch_compare,vary_pre,Category.comp_id,
    vary,write,MonoidalClosed.uncurry_curry,read,MonoidalClosed.id_eq,MonoidalClosed.uncurry_curry]
  rfl

variable (d : naturals ⟶ ambient k)

theorem signed_film (i : ℕ) :
    (signed (Coherent.stepMap d) A).atStep i = Spaces.film A d (Nat.le_succ i) :=
  consecutive A d i

/-- Read the actual closed mapping-space track from each image
triangle of the full-ordinal cocone. -/
def imageTracks : Tracks (original (Coherent.stepMap d) A) (sHom A (Coherent.apex d)) where
  atStep i := Spaces.film A d (Nat.le_succ i)
  seam i := by
    rw [← signed_film,← signed_film]
    exact (signed _ _).seam i

theorem tracks_eq : imageTracks A d = signed (Coherent.stepMap d) A := by
  have ext {D : ℕ ⥤ SSet.{u}} {X : SSet.{u}} {a b : Tracks D X} (h : a.atStep = b.atStep) : a = b := by
    cases a; cases b; congr
  exact ext (funext fun i => (signed_film A d i).symm)

theorem image_leg (i : ℕ) : endpoint _ 0 ≫ (imageTracks A d).atStep i =
    underlyingMap ((Reedy.maps A).map (Coherent.leg d i)) := by
  change endpoint _ 0 ≫ Spaces.film A d (Nat.le_succ i) = _
  rw [← consecutive,← Category.assoc]
  refine (congrArg (fun g => g ≫ _) (Reedy.start_track (Coherent.stepMap d) A i)).trans ?_
  exact congrArg underlyingMap (Reedy.evaluate_leg (Coherent.stepMap d) A i)

/-- For perfect A and arbitrary Kan target, the comparison determined
by all the signed adjacent paths is a simplicial homotopy equivalence. -/
theorem coherent (h : PerfectNerve.Good A) (Y : SSet.{u}) [SSet.KanComplex Y] :
    EquivMap ((imageTracks A d).compare Y) ∧
      ∀ i, sample (imageTracks A d) i = Spaces.film A d (Nat.le_succ i) := by
  refine ⟨?_,fun i => sample_eq _ _⟩
  rw [tracks_eq]
  exact signed_equiv _ _ h Y

end GLCFoundations.Spaces.Straight
