import GLCUnionLimit
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly.Union.Tower
open scoped Classical
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {S K X Y : SSet.{u}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}
variable (T : Tower K) (d : K ⟶ S)

open Shell (source)
structure Steps (T : Tower K) (d : K ⟶ S) where
  x : ∀ i, T.U d i _⦋0⦌
  initial : ∀ i, IsColimitVertex _ (x i)
  a : ∀ i, T.U d i _⦋1⦌
  start : ∀ i, src (a i) = x i
  finish : ∀ i, (T.U d i).δ 0 (a i) = (T.step d i).app _ (x (i+1))

theorem steps (h : ∀ i, HasColimit (T.part d i)) : Nonempty (Steps T d) := by
  choose x hx using h
  choose a l r using fun i =>
    (anchored_of_initial (hx i)).edge ((T.step d i).app _ (x (i+1)))
  exact ⟨x,hx,a,l,r⟩

namespace Steps
variable {T d} (F : Steps T d)

/-- One mixed simplex per step. Its diagonal and the preceding
zeroth face agree after restriction, in every parameter dimension. -/
@[ext] structure Witness (F : Steps T d) (n : ℕ) where
  tile : ∀ i, (D (D (T.U d i))) _⦋n⦌
  front : ∀ i, source (D (T.U d i)) n (tile i) = F.a i
  seam : ∀ i, (T.U d i).δ 0 (tile i) = (T.step d i).app _
    ((drop (D (T.U d (i+1)))).app (op ⦋n⦌) (tile (i+1)))

variable {F}
def Witness.pull (θ : ⦋m⦌ ⟶ ⦋n⦌) (z : Witness F n) : Witness F m where
  tile i := (D (D (T.U d i))).map θ.op (z.tile i)
  front i := (Frame.source_pull _ _).trans (z.front i)
  seam i := (Frame.edge_pull θ _ (z.seam i)).trans (congrArg ((T.step d i).app _)
    (FunctorToTypes.naturality _ _ (drop (D (T.U d (i+1)))) θ.op _).symm)

variable (F)
def bridge : SSet.{u} where
  obj t := Witness F t.unop.len
  map θ := Witness.pull (Right.arr θ.unop)
  map_id _ := by
    funext z
    exact Witness.ext (funext fun i => FunctorToTypes.map_id_apply (D (D (T.U d i))) _)
  map_comp θ ψ := by
    funext z
    exact Witness.ext (funext fun i => FunctorToTypes.map_comp_apply (D (D (T.U d i))) θ ψ _)

def tile (i : ℕ) : F.bridge ⟶ D (D (T.U d i)) where
  app _ z := z.tile i
  naturality _ _ _ := rfl

abbrev leg (i : ℕ) := F.tile i ≫ drop (D (T.U d i))

def tails : F.bridge ⟶ T.families d where
  app t z := {
    atStage i := (T.U d i).δ 0 ((F.leg i).app t z)
    compat i := by
      refine (FunctorToTypes.naturality _ _ (T.step d i) (SimplexCategory.δ 0).op _).trans ?_
      exact (congrArg ((T.U d i).δ 0) (z.seam i).symm).trans
        (Frame.same_tail.trans (Span.Under.tail_app _).symm) }
  naturality _ _ θ := by
    funext z
    exact Family.ext (funext fun i => congrFun
      (((F.leg i) ≫ drop (T.U d i)).naturality θ) z)

def toUnion := F.tails ≫ (T.comparison d).inv

theorem tail_eq (z : Witness F n) (i : ℕ) :
    (T.view d i).app _ (F.toUnion.app (op ⦋n⦌) z) =
      (T.U d i).δ 0 ((F.leg i).app (op ⦋n⦌) z) :=
  congrArg (fun x => Family.atStage x i) (T.read_glue d (F.tails.app (op ⦋n⦌) z))

end Steps
end GLCFoundations.CoherentNerve.Cocones.Assembly.Union.Tower
