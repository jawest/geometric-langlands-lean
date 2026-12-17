import GLCBridgePort

/-! An arrow followed by a parameter block. Reconstruct the mixed simplex from its second leg and its long track using cartesian precomposition. -/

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
open FieldStages.Weights.Sums (tail_surj)

abbrev pre (f : X ⟶ Y) (Z : Kan.{u}) : sHom Y Z ⟶ sHom X Z :=
  Spaces.restrict f Z.val

theorem precomp (Z : Kan.{u}) (f : X ⟶ Y) :
    (λ_ (sHom Y Z)).inv ≫ (eHomEquiv SSet f ▷ sHom Y Z) ≫
      sHomComp X Y Z = pre f Z := by
  change (λ_ _).inv ≫ MonoidalClosed.curry' (show X.val ⟶ Y.val from f) ▷ _ ≫
    MonoidalClosed.comp X.val Y.val Z.val = _
  rw [MonoidalClosed.curry'_whiskerRight_comp, Iso.inv_hom_id_assoc]

theorem lift_tail (x : Cell a X) (c : (paths i j).obj t) :
    Right.move (x.node i) (x.node j)
      ((onTail x.val (bump i) (bump j)).app t (upPath (upPath c))) =
        (onTail a i j).app t (upPath c) := by
  have aux {m} (d : nerve.{u} _⦋m⦌) {v w : V.{u} m} (b : (paths v w).obj t) :
      (onTail d v w).app t (upPath b) = (d.map _ _).app t b :=
    same_val (x := v) (y := w) tail_pad (bumped d v) (bumped d w) rfl rfl b
  rw [aux,x.terminal]

@[ext] structure Film (a : nerve.{u} _⦋n⦌) (X : Kan.{u}) where
  run : ∀ i : V.{u} n, link (bump i) ⟶ sHom X (atPt a i)
  law : ∀ {i j : V.{u} n} {t} (b : (link (bump i)).obj t)
    (c : (paths (bump i) (bump j)).obj t),
    (run j).app t (Right.join b (upPath c)) =
      (sHomComp _ _ _).app t ((run i).app t b,(onTail a i j).app t c)
theorem lift_tail_all (x : Cell a X) (c : (paths (bump i) (bump j)).obj t) :
    Right.move (x.node i) (x.node j)
      ((onTail x.val (bump i) (bump j)).app t (upPath c)) = (onTail a i j).app t c := by
  obtain ⟨c,rfl⟩ := tail_surj c
  exact lift_tail x c
variable {f : X ⟶ Y}
open scoped ZeroObject

@[ext] structure Panel (a : nerve.{u} _⦋n⦌) (f : X ⟶ Y) where
  val : nerve.{u} _⦋n+2⦌
  front : nerve.{u}.map (base n).op val = edge f
  tail : nerve.{u}.map (tailBlock n).op val = a

theorem move_twice {A B C : Kan.{u}} (l : A = X) (r : B = C) (p : C = Y)
    (x : (sHom A B).obj t) :
    Right.move rfl p (Right.move l r x) = Right.move l (r.trans p) x := by
  subst X B C; rfl

namespace Panel
variable (w : Panel a f)
def col : Cell a Y where
  val := nerve.{u}.δ 0 w.val
  base := congrArg (fun d => d.obj (pt (last 1))) w.front
  tail := by
    change nerve.{u}.map (SimplexCategory.δ 0).op (nerve.{u}.map (SimplexCategory.δ 0).op _) = _
    rw [← FunctorToTypes.map_comp_apply,← op_comp]
    exact w.tail

def row : Cell w.col.val X :=
  ⟨w.val,congrArg (fun d => d.obj (pt (first 1))) w.front,rfl⟩

def diag : Cell a X where
  val := nerve.{u}.map (seam n).op w.val
  base := w.row.base
  tail := by
    change nerve.{u}.map (SimplexCategory.δ 0).op _ = _
    rw [← FunctorToTypes.map_comp_apply,← op_comp]
    exact w.tail

def film : Film a X where
  run i := w.row.read.run (bump i) ≫ relabel rfl (w.col.node i)
  law := by
    intro i j t b c
    change Right.move rfl (w.col.node j) ((w.row.read.run _).app t (Right.join b (upPath c))) = _
    rw [w.row.read.law,Right.move_comp _ (w.col.node i),lift_tail_all]
    rfl

theorem initial (b : (link i).obj t) :
    (w.film.run i).app t (start b) = (w.diag.read.run i).app t b := by
  exact move_twice w.row.base (w.row.node (bump i)) (w.col.node i) ((w.val.map _ _).app t (start b))

theorem stem_val (p : (link (first (n+1))).obj t) :
    Right.move rfl w.col.base ((w.row.read.run (first _)).app t p) =
      (eHomEquiv SSet f).app t PUnit.unit := by
  rw [stem_unique (n := n) p]
  refine (move_twice w.row.base (w.row.node (first _)) w.col.base ((w.val.map _ _).app t (stem n t))).trans ?_
  exact same_val (x := first 1) (y := last 1) w.front w.row.base w.col.base rfl rfl (direct t)

theorem final (b : (link i).obj t) :
    (w.film.run i).app t (finish b) = (pre f _).app t ((w.col.read.run i).app t b) := by
  change Right.move rfl (w.col.node i) ((w.row.read.run _).app t (Right.join _ _)) = _
  rw [w.row.read.law,Right.move_comp _ w.col.base,w.stem_val]
  have e : (onTail w.col.val (first _) (bump i)).app t (upPath b) = (w.col.val.map _ _).app t b :=
    same_val (x := first _) (y := bump i) (tail_pad (a := w.col.val)) (bumped w.col.val (first _)) (bumped w.col.val (bump i)) rfl rfl b
  rw [e]
  exact congrFun (NatTrans.congr_app (precomp (atPt a i) f) t) ((w.col.read.run i).app t b)
end Panel
namespace Panel

def Ends (f : X ⟶ Y) (p : Port a Y) (z : Film a X) : Prop :=
  ∀ (i : V.{u} n) (t) (b : (link i).obj t),
    (z.run i).app t (finish b) = (pre f _).app t ((p.run i).app t b)

variable (p : Port a Y) (z : Film a X) (h : Ends f p z)
abbrev assembleRun : ∀ v : V.{u} (n+1), link v ⟶ sHom X (atPt p.build.val v) :=
  casesHead (fun v => link v ⟶ sHom X (atPt p.build.val v))
    (ChosenFiniteProducts.toUnit _ ≫ eHomEquiv SSet f) z.run

theorem loop_first (c : (paths (first (n+1)) (first (n+1))).obj t) :
    (p.build.val.map _ _).app t c = unit Y t := rfl

def assembleRow (h : Ends f p z) : Port p.build.val X where
  run := assembleRun (f := f) p z
  law := by
    intro i j t b c
    obtain ⟨d,rfl⟩ := tail_surj c
    have e : (onTail p.build.val i j).app t (upPath d) = (p.build.val.map _ _).app t d :=
      same_val (x := i) (y := j) (tail_pad (a := p.build.val))
        (bumped p.build.val i) (bumped p.build.val j) rfl rfl d
    rw [e]
    obtain rfl|⟨i,rfl⟩ := Span.split i <;> obtain rfl|⟨j,rfl⟩ := Span.split j
    · rw [loop_first]
      exact (congrFun (NatTrans.congr_app (e_comp_id SSet X Y) t)
        ((eHomEquiv SSet f).app t PUnit.unit)).symm
    · rw [stem_unique (n := n) b]
      exact (h j t d).trans (congrFun (NatTrans.congr_app
        (precomp (atPt a j) f) t) ((p.run j).app t d)).symm
    · exact (not_le_of_gt (show first _ < bump i from Fin.succ_pos _)
        (SimplicialThickening.Path.le (d.obj 0))).elim
    exact z.law b d

def make (h : Ends f p z) : Panel a f where
  val := (assembleRow p z h).build.val
  front := (edge_arrow (nerve.{u}.map (base n).op (assembleRow p z h).build.val)).symm.trans
    (congrArg edge (show CoherentNerve.arrow (nerve.{u}.map (base n).op
      (assembleRow p z h).build.val) = f from (eHomEquiv SSet).symm_apply_apply f))
  tail := by
    have e := congrArg (nerve.{u}.δ 0) (assembleRow p z h).build.tail
    change nerve.{u}.map (SimplexCategory.δ 0).op (nerve.{u}.map (SimplexCategory.δ 0).op _) = _ at e
    rw [← FunctorToTypes.map_comp_apply,← op_comp] at e
    exact e.trans p.build.tail

theorem make_col : (make p z h).col.read = p := by
  have e : (make p z h).col = p.build := Cell.ext (assembleRow p z h).build.tail
  rw [e,Port.build_read]

theorem make_film : (make p z h).film = z := by
  apply Film.ext
  funext i
  apply NatTrans.ext
  funext t b
  rfl
end Panel
namespace Panel

theorem eq_of_row {b c : nerve.{u} _⦋n+1⦌} (x : Cell b X) (y : Cell c X)
    (e : b = c) (h : ∀ (i : V.{u} (n+1)) t (p : (link i).obj t),
      Right.move rfl (congrArg (fun v => atPt v i) e) ((x.read.run i).app t p) =
        (y.read.run i).app t p) : x.val = y.val := by
  subst c
  apply congrArg Cell.val
  apply Cell.injective
  apply Port.ext
  funext i
  apply NatTrans.ext
  funext t p
  exact h i t p

theorem unique (v w : Panel a f) (hc : v.col.read = w.col.read)
    (hf : v.film = w.film) : v = w := by
  apply Panel.ext
  apply eq_of_row v.row w.row (congrArg Cell.val (Cell.injective hc))
  intro i t p
  obtain rfl|⟨i,rfl⟩ := Span.split i
  · exact Cell.unmove rfl v.col.base rfl w.col.base _ _ _ _
      ((v.stem_val p).trans (w.stem_val p).symm)
  exact Cell.unmove rfl (v.col.node i) rfl (w.col.node i) _ _ _ _
    (congrArg (fun z : Film a X => (z.run i).app t p) hf)

variable (w : Panel a f) (θ : ⦋m⦌ ⟶ ⦋n⦌)
def pull : Panel (nerve.{u}.map θ.op a) f where
  val := nerve.{u}.map (Span.shift (Span.shift θ)).op w.val
  front := by rw [← FunctorToTypes.map_comp_apply,← op_comp,base_shift,w.front]
  tail := by rw [← FunctorToTypes.map_comp_apply,← op_comp,tail_shift,op_comp,
    FunctorToTypes.map_comp_apply,w.tail]

theorem pull_col : (w.pull θ).col = w.col.pull θ := by
  apply Cell.ext
  change nerve.{u}.map (SimplexCategory.δ 0).op (nerve.{u}.map _ _) = _
  rw [← FunctorToTypes.map_comp_apply,← op_comp,Span.Under.drop_shift,op_comp,
    FunctorToTypes.map_comp_apply]
  rfl

theorem pull_diag : (w.pull θ).diag = w.diag.pull θ := by
  apply Cell.ext
  change nerve.{u}.map (seam _).op (nerve.{u}.map _ _) = _
  rw [← FunctorToTypes.map_comp_apply,← op_comp,seam_shift,op_comp,
    FunctorToTypes.map_comp_apply]
  rfl

theorem pull_film {v : V.{u} m} (p : (link (bump v)).obj t) :
    ((w.pull θ).film.run v).app t p =
    (w.film.run (act θ v)).app t (Cell.pushed (Span.shift θ) p) := rfl
end Panel

end GLCFoundations.Spaces.Bridge
