import GLCBridgePanel

/-! The join over the consecutive-edge spine in every degree. The panels agree on the entire common face. -/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Bridge
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights (relabel)
open CoherentNerve.Span
open FieldStages.Weights.Sums (link casesHead)
open FieldStages.Weights.Telescope (spine generator meeting assemble assemble_gen spine_ext back_one both_left both_right upPath start finish)
open EndpointPath (I)
variable {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Kan.{u}} {i j : V.{u} n} {a : nerve.{u} _⦋n⦌}
variable {F : ℕ → Kan.{u}} (f : ∀ j, F j ⟶ F (j+1))
@[ext] structure Train (a : nerve.{u} _⦋n⦌) where
  car : ∀ j, Panel a (f j)
  seam : ∀ j, (car j).col = (car (j+1)).diag
def sequence : spine ⟶ nerve.{u} :=
  assemble (fun j => edge (f j)) (fun _ => simplicialNerveVertices.injective rfl)

theorem sequence_gen (j : ℕ) : (sequence f).app (op ⦋1⦌) (generator j) = edge (f j) :=
  assemble_gen _ _ j
variable {f}
def Train.pull (b : Train f a) (θ : ⦋m⦌ ⟶ ⦋n⦌) : Train f (nerve.{u}.map θ.op a) where
  car j := (b.car j).pull θ
  seam j := by rw [Panel.pull_col,Panel.pull_diag,b.seam]
def extract (x : ConeData (sequence f) n) (j : ℕ) : Panel x.tip (f j) where
  val := x.cells.app (op ⦋1⦌) (generator j)
  front := (congrFun (NatTrans.congr_app x.base (op ⦋1⦌)) (generator j)).trans (sequence_gen f j)
  tail := by
    rw [← back_one]
    exact congrFun (NatTrans.congr_app x.tail (op ⦋1⦌)) (generator j)

theorem boundary (v w : nerve.{u} _⦋n+2⦌) :
    (mixed nerve.{u} n).δ 0 v = (mixed nerve.{u} n).δ 1 w ↔
      nerve.{u}.δ 0 v = nerve.{u}.map (seam n).op w := by
  change nerve.{u}.map (both (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋n⦌)).op v =
    nerve.{u}.map (both (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋n⦌)).op w ↔ _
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
  cells := assemble (S := mixed nerve.{u} n) (fun j => (b.car j).val)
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
    change nerve.{u}.map (back 1 n).op (b.car j).val = _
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
  change nerve.{u}.map (both (𝟙 ⦋1⦌) θ).op _ = _
  rw [both_succ 0,both_zero]
  rfl

theorem knit_pull (b : Train f a) (θ : ⦋m⦌ ⟶ ⦋n⦌) : knit (b.pull θ) = (knit b).pull θ := by
  have e := congrArg (fun v => knit v) (unpack_pull (knit b) θ)
  dsimp only at e
  erw [knit_unpack,unpack_knit] at e
  exact e.symm

end GLCFoundations.Spaces.Bridge
