import GLCWeightDiagram

/-! # Reading the diagonal flag as a map on one homogeneous summand -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {k : Type u} [Field k] (T X : Ch k) {m n : ℕ} {t s : SimplexCategoryᵒᵖ}

variable (c : (fiber T X) _⦋n⦌) (j : vectors X) (a : (BK.flag X j) _⦋n⦌)
  {x y : V.{u} n}

abbrev node (x : V.{u} n) := (chain X j a).obj x.down
abbrev elt (x : V.{u} n) : node X j a x :=
  ⟨j,BK.contains {j} (a.obj x.down.rev) (Finset.mem_singleton_self _)⟩

theorem atLeft (x : V.{u} n) :
    (mixedCell T X c j a).obj (pt (left x)) = (stages X).obj (node X j a x) :=
  congrArg (fun d => d.obj (pt x)) (baseCell T X c j a)

theorem atRight (x : V.{u} n) :
    (mixedCell T X c j a).obj (pt (right x)) = T :=
  congrArg (fun d => d.obj (pt (Span.flip x))) (tailCell T X c j a)

abbrev step (p : (paths (old x) (old y)).obj t) : node X j a x ⟶ node X j a y :=
  (chain X j a).map (homOfLE (show x.down ≤ y.down from SimplicialThickening.Path.le (J := V (n+1)) (i := old x) (j := old y) (p.obj 0)))

theorem onLeft (p : (paths (old x) (old y)).obj t) :
    move (atLeft T X c j a x) (atLeft T X c j a y)
      (((mixedCell T X c j a).map (pt (left x)) (pt (left y))).app t (start p)) =
      (eHomEquiv SSet ((stages X).map (step X j a p))).app t PUnit.unit :=
  Span.same_val (x := x) (y := y) (baseCell T X c j a)
    (atLeft T X c j a x) (atLeft T X c j a y) rfl rfl (ahead p)

theorem onRight (p : (paths (old x) (old y)).obj t) :
    move (atRight T X c j a y) (atRight T X c j a x)
      (((mixedCell T X c j a).map (pt (right y)) (pt (right x))).app t (finish p)) =
      unit T t :=
  Span.same_val (x := Span.flip y) (y := Span.flip x) (tailCell T X c j a)
    (atRight T X c j a y) (atRight T X c j a x) rfl rfl (Span.backward p)

def readPath (x : V.{u} n) : Right.leg x ⟶ (BK.spaces T X).obj (op (node X j a x)) where
  app t b := move (atLeft T X c j a x) (atRight T X c j a x)
    (((mixedCell T X c j a).map (pt (left x)) (pt (right x))).app t (mirror b))
  naturality := by
    intro t s θ
    funext b
    have h : mirror ((Right.leg x).map θ b) =
        (paths (left x) (right x)).map θ (mirror b) := flags_ext (fun _ => rfl)
    dsimp only [types_comp_apply]
    rw [h]
    exact (congrArg (move (atLeft T X c j a x) (atRight T X c j a x))
      (congrFun (((mixedCell T X c j a).map (pt (left x)) (pt (right x))).naturality θ)
        (mirror b))).trans (move_map _ _ _ θ)

theorem comp_id_apply {A B : Ch k} (f : A ⟶ B) (z : (sHom B T).obj t) :
    (sHomComp A B T).app t ((eHomEquiv SSet f).app t PUnit.unit,
      (sHomComp B T T).app t (z,unit T t)) =
    (underlyingMap ((Outgoing.maps T).map f.op)).app t z := by
  rw [Outgoing.maps_restrict,← ConeTrack.precomposition]
  exact congrArg (fun u => (sHomComp A B T).app t ((eHomEquiv SSet f).app t PUnit.unit,u))
    (congrFun (NatTrans.congr_app (e_comp_id SSet B T) t) z)

set_option maxHeartbeats 600000 in
theorem read_join (p : (paths (old x) (old y)).obj t) (b : (Right.leg y).obj t) :
    (readPath T X c j a x).app t (Right.join p b) =
      ((BK.spaces T X).map (step X j a p).op).app t ((readPath T X c j a y).app t b) := by
  let d := mixedCell T X c j a
  have h := congrFun (NatTrans.congr_app (d.map_comp (pt (left x))
    (pt (left y)) (pt (right x))) t) (start p,Right.join (mirror b) (finish p))
  have r := congrFun (NatTrans.congr_app (d.map_comp (pt (left y))
    (pt (right y)) (pt (right x))) t) (mirror b,finish p)
  change (d.map _ _).app t (Right.join (start p) (Right.join (mirror b) (finish p))) =
    (sHomComp _ _ _).app t ((d.map _ _).app t (start p),
      (d.map _ _).app t (Right.join (mirror b) (finish p))) at h
  change (d.map _ _).app t (Right.join (mirror b) (finish p)) =
    (sHomComp _ _ _).app t ((d.map _ _).app t (mirror b),(d.map _ _).app t (finish p)) at r
  change move (atLeft T X c j a x) (atRight T X c j a x) ((d.map (pt (left x)) (pt (right x))).app t (mirror (Right.join p b))) =
    (underlyingMap ((Outgoing.maps T).map ((stages X).map (step X j a p)).op)).app t _
  rw [mirror_join,h,r,move_comp _ (atLeft T X c j a y),move_comp _ (atRight T X c j a y),
    onLeft,onRight]
  exact comp_id_apply T ((stages X).map (step X j a p)) ((readPath T X c j a y).app t b)

def diagonalFamily : Family (BK.coord T X j) n where
  maps x := readPath T X c j a x ≫ BK.part T X _ (elt X j a x)
  prepend x y t p b := by
    change (BK.part T X _ (elt X j a x)).app t ((readPath T X c j a x).app t (Right.join p b)) = _
    rw [read_join]
    exact congrFun (NatTrans.congr_app (BK.part_map T X (step X j a p).op (elt X j a x)) t) _

end GLCFoundations.FieldStages.Weights
