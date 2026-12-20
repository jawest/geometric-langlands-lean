import GLCApexCutFinal
import GLCApexFillInitial
import GLCChartColimitTerminal

/-! The terminal-vertex test on principal flags, glued by relative right-space lifts. -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ApexCut
open scoped Classical FieldStages.Weights
open CoherentNerve CoherentNerve.Cocones FilteredField
open FieldStages.Weights (ambient)
open Cylinder (Witness)
variable {J : Type u} {S T : SSet.{u+1}} {d : shape (Finset J) ⟶ S}

namespace Principal
variable {a : Finset J} {n : ℕ}
open ChartColimit (Normal fold fold_front fold_tip)

def chart (a : Finset J) : (shape (Finset J)).Subcomplex where
  obj _ := {x | ∀ i, x.down.obj i ≤ a}
  map _ := fun _ h _ => h _

def append (x : (chart a : SSet) _⦋n⦌) : Patch (Finset J) n :=
  ⟨x.val.down,a,fun i => homOfLE (x.property i),fun _ _ _ => Subsingleton.elim _ _⟩

def cap (a : Finset J) : EndCap (𝟙 (chart a : SSet)) where
  top := ⟨vertex a,fun _ => le_rfl⟩
  add {n} x := ⟨ULift.up (append x).word,by
    intro i
    change (append x).node i ≤ a
    by_cases q : i.val < n+1
    · rw [Patch.old _ q];exact x.property _
    rw [Patch.last _ q];exact le_rfl⟩
  head x := Subtype.ext (ULift.ext _ _ (append x).first)
  tail x := Subtype.ext (ULift.ext _ _ (append x).tip_eq)
  pull f x := Subtype.ext (ULift.ext _ _ ((append x).pull_word f))

/-- A flag in the full subposet is determined by its prefix and last vertex. -/
theorem ext {n} {x y : (chart a : SSet) _⦋n+1⦌}
    (p : (chart a : SSet).map (Right.initial n).op x =
      (chart a : SSet).map (Right.initial n).op y)
    (q : (chart a : SSet).map (Right.tip n).op x =
      (chart a : SSet).map (Right.tip n).op y) : x = y := by
  apply Subtype.ext
  apply ULift.ext
  refine CategoryTheory.Functor.ext ?_ (by intros; exact Subsingleton.elim _ _)
  intro a
  induction a using Fin.lastCases with
  | last => exact congrArg (fun z => z.val.down.obj 0) q
  | cast a => exact congrArg (fun z => z.val.down.obj a) p

theorem normal (a : Finset J) : Normal (cap a) := by
  let c := cap a
  constructor
  · refine ext ((c.head _).trans ?_) ((c.tail _).trans ?_)
    · change c.top = (chart a : SSet).map (Right.initial 0).op _
      rw [show Right.initial 0 = SimplexCategory.δ (1 : Fin 2) by ext a : 3;fin_cases a;rfl]
      exact (Fixed.reflexive _ _ 1).symm
    change c.top = (chart a : SSet).map (Right.tip 0).op _
    rw [show Right.tip 0 = SimplexCategory.δ (0 : Fin 2) by ext a : 3;fin_cases a;rfl]
    exact (Fixed.reflexive _ _ 0).symm
  intro n a
  refine ext ((c.head _).trans ?_) ((c.tail _).trans ?_)
  · rw [← FunctorToTypes.map_comp_apply,← op_comp,fold_front,op_id,FunctorToTypes.map_id_apply]
    rfl
  rw [← FunctorToTypes.map_comp_apply,← op_comp,fold_tip]
  exact (c.tail a).symm


theorem increasing : Monotone (@chart J) :=
  fun _ _ h _ _ e i => (show _ ≤ _ from e i).trans h

theorem cover (J : Type u) : (⨆ a : Finset J, chart a) = ⊤ := by
  apply top_unique
  intro t z _
  let a := Finset.univ.sup z.down.obj
  exact le_iSup chart a t (show z ∈ (chart a).obj _ from fun i =>
    Finset.le_sup (f:=z.down.obj) (Finset.mem_univ i))

/-- Combine actual right-space extension operations using closure
under chain unions. This does not require a cofinal sequence. -/
theorem local_to_global [SSet.Quasicategory S] {d : shape (Finset J) ⟶ S}
    (x : ConeData d 0) (h : ∀ a, IsColimitVertex _ (Overlap.seen (chart a) x)) :
    IsColimitVertex d x := by
  refine ⟨Assembly.under_quasi _,fun y => ?_⟩
  have u : ApexFill.Full x y (⨆ a : Finset J, chart a) := by
    apply ApexFill.finiteUnion _ ApexFill.chain chart increasing
    exact fun a => ⟨ApexFill.Rule.ofCovers
      (ApexFill.boundaries (h a) (Overlap.seen (chart a) y))⟩
  rw [cover] at u
  exact (ApexFill.finish u).some.contracts

end Principal

/-- The given cocone is absolute when every leg has two inverse triangles. -/
theorem absolute (x : ConeData d 0)
    (l : ∀ i, Witness S (x.cells.app _ (vertex i))) [SSet.Quasicategory T] (p : S ⟶ T) :
    IsColimitVertex _ (Spaces.applyCone p x) := by
  apply Principal.local_to_global
  intro a
  exact (ChartColimit.terminal_test (Principal.normal a) _).mpr
    (FiniteSubcomplex.Envelope.witness_map p (l a))

end GLCFoundations.ApexCut
