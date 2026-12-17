import GLCSumPort
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sums
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}

def casesHead (M : V.{u} (n+1) → Sort*) (h : M (first _)) (f : ∀ i, M (bump i))
    (i : V.{u} (n+1)) : M i :=
  Fin.cases (motive := fun j => M (ULift.up j)) h (fun j => f (ULift.up j)) i.down

theorem tail_identity (a : (ambient k) _⦋n⦌) (i : V.{u} n) :
    eId SSet (pt (bump i)) ≫ onTail a i i = eId SSet (atPt a i) := by
  rw [onTail,← Category.assoc,(pad a).map_id]
  apply NatTrans.ext
  funext t p
  exact move_unit _

theorem tail_join {l : V.{u} n} (a : (ambient k) _⦋n⦌)
    (b : (paths (bump i) (bump j)).obj t) (c : (paths (bump j) (bump l)).obj t) :
    (onTail a i l).app t (Right.join b c) = (sHomComp _ _ _).app t
      ((onTail a i j).app t b,(onTail a j l).app t c) := by
  have w : ((pad a).map _ _).app t (Right.join b c) = (sHomComp _ _ _).app t
        (((pad a).map _ _).app t b,((pad a).map _ _).app t c) :=
      congrFun (NatTrans.congr_app ((pad a).map_comp _ _ _) t) (b,c)
  change Right.move (bumped a i) (bumped a l) _ = _
  rw [w,Right.move_comp _ (bumped a j)]
  rfl

namespace Port
variable (p : Port a X)

def label (a : (ambient k) _⦋n⦌) (X : Ch k) : V.{u} (n+1) → Ch k :=
  casesHead (fun _ => Ch k) X (atPt a)

def impossible (i : V.{u} n) (S : SSet.{u}) : paths (bump i) (first _) ⟶ S where
  app _ p := (not_le_of_gt (show first _ < bump i from Fin.succ_pos _)
    (SimplicialThickening.Path.le (p.obj 0))).elim
  naturality _ _ _ := by
    funext p
    exact (not_le_of_gt (show first _ < bump i from Fin.succ_pos _)
      (SimplicialThickening.Path.le (p.obj 0))).elim

def table : ∀ x y : V.{u} (n+1), paths x y ⟶ sHom (label a X x) (label a X y) :=
  casesHead (fun x => ∀ y, paths x y ⟶ sHom (label a X x) (label a X y))
    (casesHead (fun y => paths (first _) y ⟶ sHom X (label a X y))
      (ChosenFiniteProducts.toUnit _ ≫ eId SSet X) p.run)
    (fun i => casesHead (fun y => paths (bump i) y ⟶ sHom (atPt a i) (label a X y))
      (impossible i _) (onTail a i))

theorem table_id (i : V.{u} (n+1)) :
    eId SSet (pt i) ≫ p.table i i = eId SSet (label a X i) := by
  obtain rfl|⟨i,rfl⟩ := Span.split i
  · rfl
  exact tail_identity a i

def assemble : (ambient k) _⦋n+1⦌ where
  obj := label a X
  map := p.table
  map_id := p.table_id
  map_comp i j l := by
    apply NatTrans.ext
    funext t b
    refine comp_of_strict (J := V.{u} (n+1)) _ p.table p.table_id i j l t b.1 b.2 ?_
    change ∀ (_ : (show V.{u} (n+1) from i) < j) (_ : (show V.{u} (n+1) from j) < l),
      (p.table i l).app t (Right.join b.1 b.2) =
        (sHomComp _ _ _).app t ((p.table i j).app t b.1,(p.table j l).app t b.2)
    intro hij hjl
    obtain rfl|⟨j,rfl⟩ := Span.split j
    · exact (not_lt_of_ge (Fin.zero_le i.down) hij).elim
    obtain rfl|⟨l,rfl⟩ := Span.split l
    · exact (not_lt_of_ge (Fin.zero_le _) hjl).elim
    obtain rfl|⟨i,rfl⟩ := Span.split i
    · exact p.law b.1 b.2
    exact tail_join a b.1 b.2

theorem tail : (ambient k).δ 0 p.assemble = a := by
  refine nerve_ext (C := Ch k) (n := n) (fun i => rfl) ?_
  intro i j t b
  exact same_val (x := i) (y := j) (tail_pad (a := a)) (bumped a i) (bumped a j) rfl rfl b

def build : Cell a X := ⟨p.assemble,rfl,p.tail⟩

theorem build_read : p.build.read = p := by
  apply Port.ext
  funext i
  apply NatTrans.ext
  funext t x
  rfl

end Port

end GLCFoundations.FieldStages.Weights.Sums
