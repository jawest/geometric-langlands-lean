import GLCStraightTest

/-! Apex extensions by one vertex in the Kan-space nerve. The construction follows GLCSumPort and GLCSumBuild with Kan objects and cartesian internal Homs. -/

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
abbrev atPt (a : nerve.{u} _⦋n⦌) (i : V.{u} n) := a.obj (pt i)
abbrev pad (a : nerve.{u} _⦋n⦌) := nerve.{u}.σ 0 a

theorem tail_pad : nerve.{u}.δ 0 (pad a) = a :=
  congrFun (nerve.{u}.δ_comp_σ_self (i := (0 : Fin (n+1)))) a

theorem bumped (a : nerve.{u} _⦋n⦌) (i : V.{u} n) :
    (pad a).obj (pt (bump i)) = atPt a i := congrArg (fun d => d.obj (pt i)) (tail_pad (a := a))

abbrev onTail (a : nerve.{u} _⦋n⦌) (i j : V.{u} n) :
    paths (bump i) (bump j) ⟶ sHom (atPt a i) (atPt a j) :=
  (pad a).map (pt (bump i)) (pt (bump j)) ≫ relabel (bumped a i) (bumped a j)
open FieldStages.Weights.Sums (tail_surj)
/-- All intervals that start at the new initial vertex. -/
@[ext] structure Port (a : nerve.{u} _⦋n⦌) (X : Kan.{u}) where
  run : ∀ i : V.{u} n, link i ⟶ sHom X (atPt a i)
  law : ∀ {i j : V.{u} n} {t} (b : (link i).obj t) (c : (paths (bump i) (bump j)).obj t),
    (run j).app t (Right.join b c) =
      (sHomComp _ _ _).app t ((run i).app t b,(onTail a i j).app t c)

/-- Actual simplices over a prescribed parameter simplex. -/
@[ext] structure Cell (a : nerve.{u} _⦋n⦌) (X : Kan.{u}) where
  val : nerve.{u} _⦋n+1⦌
  base : val.obj (pt (first (n+1))) = X
  tail : nerve.{u}.δ 0 val = a

namespace Cell
variable (x : Cell a X)

theorem node (i : V.{u} n) : x.val.obj (pt (bump i)) = atPt a i :=
  congrArg (fun w => w.obj (pt i)) x.tail

theorem terminal (b : (paths (bump i) (bump j)).obj t) :
    Right.move (x.node i) (x.node j) ((x.val.map _ _).app t b) = (onTail a i j).app t b := by
  obtain ⟨c,rfl⟩ := tail_surj b
  exact same_val (x := i) (y := j) (x.tail.trans tail_pad.symm) (x.node i) (x.node j)
    (bumped a i) (bumped a j) c

def read : Port a X where
  run i := x.val.map _ _ ≫ relabel x.base (x.node i)
  law := by
    intro i j t b c
    have e : (x.val.map _ _).app t (Right.join b c) = (sHomComp _ _ _).app t
        ((x.val.map _ _).app t b,(x.val.map _ _).app t c) :=
      congrFun (NatTrans.congr_app (x.val.map_comp _ _ _) t) (b,c)
    change Right.move x.base (x.node j) ((x.val.map _ _).app t (Right.join b c)) = _
    rw [e,Right.move_comp x.base (x.node i),terminal]
    rfl

theorem unmove {B B' C C' : Kan.{u}} (l : B = X) (r : C = Y) (l' : B' = X) (r' : C' = Y)
    (p : B = B') (q : C = C') (v : (sHom B C).obj t) (w : (sHom B' C').obj t)
    (h : Right.move l r v = Right.move l' r' w) : Right.move p q v = w := by
  subst B B' C C';exact h

theorem injective : Function.Injective (read (a := a) (X := X)) := by
  intro x y h
  apply Cell.ext
  have e (v : V.{u} (n+1)) : x.val.obj (pt v) = y.val.obj (pt v) := by
    obtain rfl|⟨v,rfl⟩ := Span.split v
    · exact x.base.trans y.base.symm
    exact (x.node v).trans (y.node v).symm
  apply nerve_ext e
  intro i j t p
  obtain rfl|⟨i,rfl⟩ := Span.split i <;> obtain rfl|⟨j,rfl⟩ := Span.split j
  · have u : p = unit (pt (first (n+1))) t := by
      apply flags_ext
      intro l
      ext z
      change z ∈ (p.obj l).I ↔ z = first _
      exact ⟨fun h => le_antisymm ((p.obj l).le_right _ h) ((p.obj l).left_le _ h),
        fun h => h.symm ▸ (p.obj l).left⟩
    rw [u,show (x.val.map _ _).app t (unit _ t) = unit _ t from
      congrFun (NatTrans.congr_app (x.val.map_id _) t) PUnit.unit,move_unit]
    exact (congrFun (NatTrans.congr_app (y.val.map_id _) t) PUnit.unit).symm
  · have w := congrArg (fun f : Port a X => (f.run j).app t p) h
    exact unmove x.base (x.node j) y.base (y.node j) _ _ _ _ w
  · exact (not_le_of_gt (show first _ < bump i from Fin.succ_pos _)
      (SimplicialThickening.Path.le (p.obj 0))).elim
  exact unmove (x.node i) (x.node j) (y.node i) (y.node j) _ _ _ _
    ((x.terminal p).trans (y.terminal p).symm)
end Cell
theorem tail_identity (a : nerve.{u} _⦋n⦌) (i : V.{u} n) :
    eId SSet (pt (bump i)) ≫ onTail a i i = eId SSet (atPt a i) := by
  rw [onTail,← Category.assoc,(pad a).map_id]
  apply NatTrans.ext
  funext t p
  exact move_unit _

theorem tail_join {l : V.{u} n} (a : nerve.{u} _⦋n⦌)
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

def label (a : nerve.{u} _⦋n⦌) (X : Kan.{u}) : V.{u} (n+1) → Kan.{u} :=
  casesHead (fun _ => Kan.{u}) X (atPt a)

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

def assemble : nerve.{u} _⦋n+1⦌ where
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

theorem tail : nerve.{u}.δ 0 p.assemble = a := by
  refine nerve_ext (C := Kan.{u}) (n := n) (fun i => rfl) ?_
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
namespace Cell
variable (x : Cell a X) (θ : ⦋m⦌ ⟶ ⦋n⦌)

def pull : Cell (nerve.{u}.map θ.op a) X where
  val := nerve.{u}.map (Span.shift θ).op x.val
  base := x.base
  tail := by
    change nerve.{u}.map (SimplexCategory.δ 0).op _ = _
    rw [← FunctorToTypes.map_comp_apply,← op_comp,Span.Under.drop_shift,
      op_comp,FunctorToTypes.map_comp_apply]
    exact congrArg (nerve.{u}.map θ.op) x.tail

abbrev pushed {v : V.{u} m} (p : (link v).obj t) : (link (act θ v)).obj t :=
  (((SimplicialThickening.functor (act (Span.shift θ))).map (pt (first _)) (pt (bump v))).app t p)

theorem pull_read {v : V.{u} m} (p : (link v).obj t) :
    ((x.pull θ).read.run v).app t p =
      (x.read.run (act θ v)).app t (pushed θ p) := rfl
end Cell

end GLCFoundations.Spaces.Bridge
