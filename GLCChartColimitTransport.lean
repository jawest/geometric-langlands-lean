import GLCChartColimitStrict
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ChartColimit
open CoherentNerve CoherentNerve.Cocones Assembly
open Span.Under (RightInitial)
open Cylinder (Witness)
open FilteredField
open Lifting (BeforeLast)
variable {S X Y K L : SSet.{u+1}} {k : Type u} [Field k]

open scoped LinearPost
open LinearPost
variable {F : Type} [Field F] {J : Type}
local notation "N" => LinearPost.nerve F
variable {T : BranchRect.Input J (LinearPost.nerve F)} (p : BranchRect.Steps T)
variable {B : SSet.{1}} [SSet.Quasicategory B] {d : BranchRect.K.{1} J ⟶ LinearPost.nerve F}
  {c : ConeData d 1}
open Spaces (applyCone)

theorem strict_test (q : N ⟶ B) :
    IsColimitVertex (strictD p ≫ q) (applyCone q (cone p)) ↔
      Witness B (q.app _ (edge p.h)) := by
  rw [terminal_test (normal (finalPoint J))]
  change Witness B (q.app _ ((cone p).cells.app _ (FilteredField.vertex (top J)))) ↔ _
  rw [leg]

/-- The actual strict replacement tests colimit initiality after
any simplicial functor into a quasicategory, including toKan. -/
theorem chart_iff (q : N ⟶ B) (r : BranchRect.Steps (BranchRect.input c)) :
    Universal (X:=under (d ≫ q)) (applyCone q c) ↔
      IsColimitVertex (strictD r ≫ q) (applyCone q (cone r)) :=
  (criterion (applyCone q c)).trans ((cancel q r).trans (strict_test r q).symm)

variable {D : shape (Index J) ⟶ LinearPost.nerve F}
theorem colimit_iff (z : ConeData D 0) (q : N ⟶ B)
    (r : BranchRect.Steps (BranchRect.input ((chart J).reach z))) :
    IsColimitVertex (D ≫ q) (applyCone q z) ↔
      IsColimitVertex (strictD r ≫ q) (applyCone q (cone r)) :=
  (mapped_iff (normal (finalPoint J)) (includeBase J) z q).trans (chart_iff q r)

open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)

variable {G : shape (Index J) ⟶ ambient F}

abbrev image (A : Ch F) (z : ConeData G 0) := applyCone (toModules A) z

theorem field_iff (A : Ch F) (z : ConeData G 0)
    (r : BranchRect.Steps (BranchRect.input ((chart J).reach (image A z)))) :
    IsColimitVertex (G ≫ Spaces.toSpaces A) (applyCone (Spaces.toSpaces A) z) ↔
      IsColimitVertex (strictD r ≫ toKan F) (applyCone (toKan F) (cone r)) := by
  letI := Spaces.quasicategory.{0}
  rw [terminal_test (normal (finalPoint J)),strict_test]
  let t := z.cells.app _ (FilteredField.vertex (top J))
  change Witness Spaces.nerve ((Spaces.toSpaces A).app _ t) ↔ _
  rw [← forget_eq]
  exact cancel (toKan F) r

theorem mapped_colimit (A : Ch F) (z : ConeData G 0) (h : IsColimitVertex G z)
    (r : BranchRect.Steps (BranchRect.input ((chart J).reach (image A z)))) :
    IsColimitVertex (strictD r ≫ toKan F) (applyCone (toKan F) (cone r)) := by
  letI := Spaces.quasicategory.{0}
  exact (field_iff A z r).mp (Capped.absolute _ (cap (finalPoint J)) h)

end GLCFoundations.ChartColimit
