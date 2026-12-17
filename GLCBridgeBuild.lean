import GLCBridgeDisplay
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
variable {b d : Data f 0}

namespace Display
variable (w : Display b d n)
def port : Port (peak (apex d) n) (apex b) where
  run := w.x
  law := by
    intro i j t p c
    rw [peak_unit]
    exact (w.join p c).trans (right_unit _).symm

def line (l : ℕ) : ∀ i : V.{u} (n+1), link i ⊗ I ⟶ sHom (F l) (atPt w.port.build.val i) :=
  casesHead (fun v => link v ⊗ I ⟶ sHom (F l) (atPt w.port.build.val v))
    ({app := fun t z => (track b l).app t z.2
      naturality := fun _ _ φ => funext fun x => congrFun ((track b l).naturality φ) x.2})
    (fun i => (separate i ▷ I) ≫ w.sq l i)

theorem line_ins (l) (p : (link i).obj t) (s r : I.obj t) :
    (w.line l (bump i)).app t (ins p s,r) = (w.sq l i).app t ((p,s),r) := by
  change (w.sq l i).app t (((erase i).app t (ins p s),bit (ins p s)),r) = _
  rw [erase_ins,bit_ins]

def grid : Grid f w.port.build.val where
  run := w.line
  seam := by
    intro l i t p
    obtain rfl|⟨i,rfl⟩ := Span.split i
    · exact (view b).seam l (first 0) t (direct t)
    exact w.seam l i t ((erase i).app t p) (bit p)
  law := by
    intro l i j t p r c
    obtain ⟨q,rfl⟩ := FieldStages.Weights.Sums.tail_surj c
    have h : (onTail w.port.build.val i j).app t (upPath q) = (w.port.build.val.map _ _).app t q :=
      same_val (x := i) (y := j) (tail_pad (a := w.port.build.val))
        (bumped w.port.build.val i) (bumped w.port.build.val j) rfl rfl q
    rw [h]
    obtain rfl|⟨i,rfl⟩ := Span.split i <;> obtain rfl|⟨j,rfl⟩ := Span.split j
    · exact (right_unit ((track b l).app t r)).symm
    · rw [stem_unique (n := n) p]
      rw [← show ins q (clock t 1) = Right.join (stem n t) (upPath q) from ins_finish q,w.line_ins]
      exact w.high l j t q r
    · exact (not_le_of_gt (show first _ < bump i from Fin.succ_pos _)
        (SimplicialThickening.Path.le (q.obj 0))).elim
    rw [← recover p,← ins_join,w.line_ins,w.line_ins,w.trim]
    change _ = (sHomComp _ _ _).app t (_, (onTail (peak (apex d) n) i j).app t q)
    rw [peak_unit]
    exact (right_unit _).symm

abbrev data := knit w.grid.train

theorem seen : view w.data = w.grid := by
  exact (congrArg Train.grid (unpack_knit w.grid.train)).trans w.grid.train_grid

def realize : (Out b d) _⦋n⦌ := by
  refine ⟨⟨w.data,?_⟩,?_⟩
  · change w.data.pull (frontPt n) = b
    apply data_ext (b := w.data.pull (frontPt n)) (d := b) (simplicialNerveVertices.injective rfl)
    intro l i t p r
    have hi : i = first 0 := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
    subst i
    rw [view_pull,w.seen,single p]
    rfl
  change w.data.pull (drop n) = d.pull (zero n)
  have e : d.tip = point (apex d) := simplicialNerveVertices.injective rfl
  apply data_ext (w.port.build.tail.trans (congrArg (nerve.{u}.map (zero n).op) e.symm))
  intro l i t p r
  rw [view_pull,w.seen,view_pull,single (Cell.pushed (zero n) p)]
  change (w.line l (bump i)).app t (start p,r) = (track d l).app t r
  rw [← ins_start,line_ins,w.low]

theorem realize_display : Out.display w.realize = w := by
  apply Display.ext
  · rfl
  funext l i
  apply NatTrans.ext
  funext t u
  change ((view w.data).run l (bump i)).app t (ins u.1.1 u.1.2,u.2) = _
  rw [w.seen]
  exact w.line_ins l u.1.1 u.1.2 u.2

end Display

end GLCFoundations.Spaces.Bridge
