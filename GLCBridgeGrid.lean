import GLCBridgeIndex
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
variable {F : ℕ → Kan.{u}} {f : ∀ j, F j ⟶ F (j+1)}

/-- One actual path-valued family at every vertex in the parameter block. -/
@[ext] structure Grid (f : ∀ j, F j ⟶ F (j+1)) (a : nerve.{u} _⦋n⦌) where
  run : ∀ l (i : V.{u} n), link i ⊗ I ⟶ sHom (F l) (atPt a i)
  seam : ∀ l i t (b : (link i).obj t), (run l i).app t (b,clock t 1) =
    (pre (f l) _).app t ((run (l+1) i).app t (b,clock t 0))
  law : ∀ l {i j : V.{u} n} {t} (b : (link i).obj t) (r : I.obj t)
    (c : (paths (bump i) (bump j)).obj t),
    (run l j).app t (Right.join b c,r) =
      (sHomComp _ _ _).app t ((run l i).app t (b,r),(onTail a i j).app t c)

def Train.grid (b : Train f a) : Grid f a where
  run l i := insert i ≫ ((b.car l).film.run i)
  seam := by
    intro l i t p
    change ((b.car l).film.run i).app t (ins p _) =
      (pre (f l) _).app t (((b.car (l+1)).film.run i).app t (ins p _))
    rw [ins_start,ins_finish,Panel.initial,Panel.final,b.seam]
  law := by
    intro l i j t p r c
    change ((b.car l).film.run j).app t (ins (Right.join p c) r) = _
    rw [ins_join,Film.law]
    rfl

namespace Grid
variable (w : Grid f a)
def port (l : ℕ) : Port a (F l) where
  run i := PathExtension.endpoint _ 0 ≫ w.run l i
  law := fun b c => w.law l b _ c

def film (l : ℕ) : Film a (F l) where
  run i := separate i ≫ w.run l i
  law := by
    intro i j t b c
    rw [← recover b,← ins_join]
    change (w.run l j).app t ((erase j).app t (ins _ _),bit (ins _ _)) =
      (sHomComp _ _ _).app t ((w.run l i).app t ((erase i).app t (ins _ _),bit (ins _ _)),_)
    rw [erase_ins,bit_ins,erase_ins,bit_ins,w.law]

theorem film_ins (l : ℕ) (b : (link i).obj t) (r : I.obj t) :
    ((w.film l).run i).app t (ins b r) = (w.run l i).app t (b,r) := by
  change (w.run l i).app t ((erase i).app t (ins b r),bit (ins b r)) = _
  rw [erase_ins,bit_ins]

def car (l : ℕ) : Panel a (f l) :=
  Panel.make (w.port (l+1)) (w.film l) (by
    intro i t b
    rw [← ins_finish,w.film_ins]
    exact w.seam l i t b)

theorem diag (l) : (w.car l).diag.read = w.port l := by
  apply Port.ext
  funext i
  apply NatTrans.ext
  funext t b
  rw [← Panel.initial,← ins_start,car,Panel.make_film,w.film_ins]
  rfl

def train : Train f a where
  car := w.car
  seam l := Cell.injective (by rw [w.diag,car,Panel.make_col])

theorem train_grid : w.train.grid = w := by
  apply Grid.ext
  funext l i
  apply NatTrans.ext
  funext t x
  change ((w.car l).film.run i).app t (ins x.1 x.2) = _
  rw [car,Panel.make_film,w.film_ins]
  rfl

end Grid

theorem grid_injective {b d : Train f a} (h : b.grid = d.grid) : b = d := by
  have eq (l) : (b.car l).film = (d.car l).film := by
    apply Film.ext
    funext i
    apply NatTrans.ext
    funext t p
    rw [← recover p]
    exact congrArg (fun z : Grid f a => (z.run l i).app t ((erase i).app t p,bit p)) h
  apply Train.ext
  funext l
  apply Panel.unique _ _ _ (eq l)
  rw [b.seam,d.seam]
  apply Port.ext
  funext i
  apply NatTrans.ext
  funext t p
  rw [← Panel.initial,← Panel.initial,eq]

end GLCFoundations.Spaces.Bridge
