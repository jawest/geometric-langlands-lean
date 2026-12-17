import GLCReedyCocone
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
open CoherentNerve CochainComplex HomologicalComplex SimplicialModule
open scoped Classical ZeroObject
variable {k : Type u} [Field k] {F : ℕ → Ch k} (f : ∀ i, F i ⟶ F (i+1))
variable {A B C : Ch k} {i j : ℕ}
local notation "Q" => HomotopyCategory.quotient (Mod k) (ComplexShape.up ℤ)
open HomComplex SimplicialCategory MonoidalCategory PathExtension
open Mapping (Space)

open SSet.modelCategoryQuillen
variable (A)

/-- A cofibrant sequence of actual Kan complexes with a natural
projection which is a based simplicial homotopy equivalence at each index. -/
abbrev augmented :=
  whiskerRight (whiskerRight (projection f) (maps A)) (forgetToSSet k)

theorem pointwise (i) : BasedEquiv ((whiskerRight (projection f) (maps A)).app i) :=
  equivalence _ (fun n => iso_proj (F := F) n A i)

theorem cofibrant (i) :
    HomotopicalAlgebra.Cofibration ((diagram f A).map (homOfLE (Nat.le_succ i))) :=
  (cofibration_iff _).mpr (cofibration f A i)

theorem kan_stage (i) : SSet.KanComplex ((diagram f A).obj i) :=
  SimplicialModule.kan (mappingModule k A (stage F i))

theorem erase_equiv : BasedEquiv (erase f A) :=
  equivalence _ (fun n => normalized_erase f n A)

variable {A}
theorem evaluate_equiv (a : PerfectNerve.Good A) : BasedEquiv (evaluate f A) :=
  equivalence _ (fun n => iso_evaluate f n a)

abbrev pre (g : A ⟶ B) := (curry.obj (simplicialMapping (A := Mod k) k)).map g.op

theorem natural (g : A ⟶ B) :
    colimMap (onSource (transition f) g) ≫ evaluate f A =
      evaluate f B ≫ (pre g).app (telescope f) := by
  apply colimit.hom_ext
  intro i
  rw [← assoc,ι_colimMap,assoc,← assoc (colimit.ι _ i) (evaluate f B)]
  change (pre g).app (stage F i) ≫ enter f A i ≫ evaluate f A =
    (enter f B i ≫ evaluate f B) ≫ _
  rw [enter_evaluate,enter_evaluate]
  exact ((pre g).naturality (out f i)).symm

theorem erase_natural (g : A ⟶ B) :
    colimMap (onSource (transition f) g) ≫ erase f A =
      erase f B ≫ colimMap (onSource f g) := by
  apply colimit.hom_ext
  intro i
  rw [← assoc,ι_colimMap,assoc,← assoc (colimit.ι _ i) (erase f B)]
  change (pre g).app (stage F i) ≫ enter f A i ≫ erase f A =
    (enter f B i ≫ erase f B) ≫ _
  rw [enter_erase,enter_erase,assoc,ι_colimMap,← assoc,← assoc]
  exact congrArg (fun z => z ≫ colimit.ι (spaces f A) i) ((pre g).naturality (proj F i)).symm

open Coherent (stepMap)
variable (D : naturals ⟶ ambient k)

/-- Colimit of a cofibrant replacement, with the images of all the legs
and parameterized adjacent tracks of the original coherent cocone. -/
theorem sequential (a : PerfectNerve.Good A) :
    Cocones.IsColimitVertex D (Coherent.chosen D) ∧
    Nonempty (IsColimit ((forgetToSSet k).mapCocone
      (colimit.cocone (spaces (transition (stepMap D)) A)))) ∧
    BasedEquiv (erase (stepMap D) A) ∧ BasedEquiv (evaluate (stepMap D) A) ∧
    ∀ i, Coherent.actualLeg D i = edge (Coherent.leg D i) ∧
      leg (stepMap D) A i ≫ evaluate (stepMap D) A = (maps A).map (Coherent.leg D i) ∧
      track (stepMap D) A i ≫ underlyingMap (evaluate (stepMap D) A) =
        film A (Coherent.path D (Nat.le_succ i)) :=
  ⟨Coherent.universal D,⟨erasedColimit _ _⟩,erase_equiv _ _,evaluate_equiv _ a,
    fun i => ⟨Coherent.leg_eq D i,evaluate_leg _ _ i,evaluate_track _ _ i⟩⟩

end GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
