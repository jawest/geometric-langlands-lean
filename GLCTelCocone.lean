import GLCTelSequence

/-! Identify trains with the actual join-defined cocones. All higher simplices of the indexing spine are degeneracies of the generators. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
open Sums
open PathExtension EndpointPath
open scoped ZeroObject
variable {F : ℕ → Ch k} {f : ∀ j, F j ⟶ F (j+1)}
open CochainComplex HomologicalComplex

def extract (x : ConeData (sequence f) n) (j : ℕ) : Panel x.tip (f j) where
  val := x.cells.app (op ⦋1⦌) (generator j)
  front := (congrFun (NatTrans.congr_app x.base (op ⦋1⦌)) (generator j)).trans (sequence_gen f j)
  tail := by
    rw [← back_one]
    exact congrFun (NatTrans.congr_app x.tail (op ⦋1⦌)) (generator j)

theorem boundary (v w : (ambient k) _⦋n+2⦌) :
    (mixed (ambient k) n).δ 0 v = (mixed (ambient k) n).δ 1 w ↔
      (ambient k).δ 0 v = (ambient k).map (seam n).op w := by
  change (ambient k).map (both (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋n⦌)).op v =
    (ambient k).map (both (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋n⦌)).op w ↔ _
  rw [both_left,both_right]
  rfl

def unpack (x : ConeData (sequence f) n) : Train f x.tip where
  car := extract x
  seam j := by
    apply Cell.ext
    apply (boundary _ _).mp
    refine (congrFun (x.cells.naturality (SimplexCategory.δ (0 : Fin 2)).op) (generator j)).symm.trans ?_
    refine (congrArg (x.cells.app (op ⦋0⦌)) (meeting j)).trans ?_
    exact congrFun (x.cells.naturality (SimplexCategory.δ (1 : Fin 2)).op) (generator (j+1))

def knit (b : Train f a) : ConeData (sequence f) n where
  tip := a
  cells := assemble (S := mixed (ambient k) n) (fun j => (b.car j).val)
    (fun j => (boundary _ _).mpr (congrArg Cell.val (b.seam j)))
  base := by
    apply spine_ext
    intro j
    rw [NatTrans.comp_app,types_comp_apply,assemble_gen,sequence_gen]
    exact (b.car j).front
  tail := by
    apply spine_ext
    intro j
    rw [NatTrans.comp_app,types_comp_apply,assemble_gen]
    change (ambient k).map (back 1 n).op (b.car j).val = _
    rw [back_one]
    exact (b.car j).tail

theorem knit_gen (b : Train f a) (j : ℕ) :
    (knit b).cells.app (op ⦋1⦌) (generator j) = (b.car j).val := by
  unfold knit
  exact assemble_gen _ (fun j => (boundary _ _).mpr (congrArg Cell.val (b.seam j))) j

theorem unpack_knit (b : Train f a) : unpack (knit b) = b := by
  apply Train.ext
  funext j
  exact Panel.ext (knit_gen b j)

theorem knit_unpack (x : ConeData (sequence f) n) : knit (unpack x) = x := by
  apply ConeData.ext
  · rfl
  exact spine_ext (knit_gen (unpack x))

theorem unpack_pull (x : ConeData (sequence f) n) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    unpack (x.pull θ) = (unpack x).pull θ := by
  apply Train.ext
  funext j
  apply Panel.ext
  change (ambient k).map (both (𝟙 ⦋1⦌) θ).op _ = _
  rw [both_succ 0,both_zero]
  rfl

theorem knit_pull (b : Train f a) (θ : ⦋m⦌ ⟶ ⦋n⦌) : knit (b.pull θ) = (knit b).pull θ := by
  have e := congrArg (fun v => knit v) (unpack_pull (knit b) θ)
  dsimp only at e
  erw [knit_unpack,unpack_knit] at e
  exact e.symm

end GLCFoundations.FieldStages.Weights.Telescope
