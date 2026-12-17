import GLCSweepEnd
/-! # Combining simplicial homotopies by addition of the mixed maps

Only the mixed maps are combined. The prescribed source and target
blocks stay fixed.
-/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sweep
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {k : Type u} [Field k] (T X : Ch k) {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {p q l r : ℕ}
variable (c : (fiber T X) _⦋n⦌) (d : StringOf X p)
  {i i' : V.{u} p} {j j' : V.{u} n}

variable (u v : (fiber T X) _⦋n⦌)

def combine : Recipe T X n where
  map d i j := {
    app t a := (show (M T X (atStage X d i)).obj t from
      read T X c d a + read T X u d a - read T X v d a)
    naturality := by
      intro s t θ
      funext a
      change read T X c d ((cross i j).map θ a) + _ - _ =
        ((M T X (atStage X d i)).map θ).hom (_ + _ - _)
      rw [map_sub,map_add,read_map,read_map,read_map] }
  before := by
    intro p d i i' j t b a
    dsimp only
    let f := arrow X d b
    change _ = (((Outgoing.tower T X).map f.op).app t).hom (_ + _ - _)
    rw [map_sub,map_add,read_base T X c d b a f,read_base T X u d b a f,read_base T X v d b a f]
    rfl
  after := by
    intro p d i j j' t a b
    dsimp only
    rw [read_tail,read_tail,read_tail]

theorem combine_pull (g : ⦋m⦌ ⟶ ⦋n⦌) :
    Compatible T X (combine T X c u v)
      (combine T X ((fiber T X).map g.op c) ((fiber T X).map g.op u) ((fiber T X).map g.op v)) g := by
  intro p q d f i j t a
  dsimp only [eval,combine]
  rw [Sweep.read_reindex,Sweep.read_reindex,Sweep.read_reindex]

theorem combine_self : Compatible T X (combine T X c u v) (combine T X c u v) (𝟙 ⦋n⦌) := by
  intro p q d f i j t a
  have e := combine_pull T X c u v (𝟙 ⦋n⦌) d f a
  rw [op_id,FunctorToTypes.map_id_apply,FunctorToTypes.map_id_apply,FunctorToTypes.map_id_apply] at e
  exact e

def affine := build T X (combine T X c u v) (combine_self T X c u v)

theorem affine_pull (g : ⦋m⦌ ⟶ ⦋n⦌) :
    affine T X ((fiber T X).map g.op c) ((fiber T X).map g.op u) ((fiber T X).map g.op v) =
    (fiber T X).map g.op (affine T X c u v) :=
  build_map T X _ (combine_self T X c u v) g _ (combine_self T X _ _ _) (combine_pull T X c u v g)

theorem affine_read (a : (cross i j).obj t) :
    read T X (affine T X c u v) d a = read T X c d a + read T X u d a - read T X v d a :=
  read_build T X _ d (combine_self T X c u v) a

theorem first_cancel : affine T X c u c = u := by
  apply Sweep.ext
  intro p d i j t a
  rw [affine_read,add_comm,add_sub_cancel_right]

theorem second_cancel : affine T X c u u = c := by
  apply Sweep.ext
  intro p d i j t a
  rw [affine_read,add_sub_cancel_right]

end GLCFoundations.FieldStages.Weights.Sweep
