import GLCUnionFlagDisplay
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Resolution

variable {J : Type u} {k : Type u} [Field k] {F : J → Ch k} {A : Ch k}
variable {n m : ℕ} {t r : SimplexCategoryᵒᵖ} {i j : V.{u} n}
variable {X : SSet.{u}} {Y Z W : Kan.{u}}
open Bridge (atPt Cell onTail tail_pad bumped peak peak_unit Port frontPt zero drop single)
open CoherentNerve.Span (same_val direct)
variable {b d : Data (stages F A) 0}

open CoherentNerve.Span (stem_unique stem bit)
open FieldStages.Weights.Telescope (start finish)
open Bridge (ins ins_start ins_finish ins_join ins_push erase erase_ins recover bit_ins separate)

namespace Display
variable (w : Display b d n)
def port : Port (peak (apex d) n) (apex b) where
  run := w.x
  law := by
    intro i j t p c
    rw [peak_unit]
    exact (w.join p c).trans (Bridge.right_unit _).symm

def line : Corners F A w.port.build.val :=
  Sums.casesHead (fun v => link v ⟶ maps (bar F A) (atPt w.port.build.val v).val)
    ({app := fun t _ => track b t
      naturality := fun _ _ φ => funext fun _ => (track_nat b φ).symm})
    (fun i => separate i ≫ w.sq i)

theorem line_ins (p : (link i).obj t) (s : I.obj t) :
    (w.line (bump i)).app t (ins p s) = (w.sq i).app t (p,s) := by
  change (w.sq i).app t ((erase i).app t (ins p s),bit (ins p s)) = _
  rw [erase_ins,bit_ins]

theorem law : Law w.line := by
  intro i j t p q
  obtain rfl|⟨i,rfl⟩ := Span.split i <;> obtain rfl|⟨j,rfl⟩ := Span.split j
  · exact (right_id (track b t)).symm
  · rw [stem_unique (n := n) p]
    rw [← show ins q (clock t 1) = Right.join (stem n t) (upPath q) from ins_finish q,w.line_ins]
    exact w.high j t q
  · exact (not_le_of_gt (show first _ < bump i from Fin.succ_pos _)
      (SimplicialThickening.Path.le (q.obj 0))).elim
  rw [← recover p,← ins_join,w.line_ins,w.line_ins,w.trim]
  change _ = (Times _ (apex d) (apex d)).app t (_, (Bridge.onTail (peak (apex d) n) i j).app t q)
  rw [peak_unit]
  exact (right_id _).symm

abbrev data := Subsets.build (unfoldRows w.line w.law)

theorem seen : row w.data = w.line := by
  unfold row data
  rw [view_build]
  funext i
  exact represent.apply_symm_apply _

def realize : (Out b d) _⦋n⦌ := by
  refine ⟨⟨w.data,?_⟩,?_⟩
  · change w.data.pull (frontPt n) = b
    apply data_ext (c := w.data.pull (frontPt n)) (e := b) (simplicialNerveVertices.injective rfl)
    intro i t p
    have hi : i = first 0 := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
    subst i
    rw [row_pull,w.seen,single p]
    rfl
  change w.data.pull (drop n) = d.pull (zero n)
  have e : d.tip = Right.point (apex d) := simplicialNerveVertices.injective rfl
  apply data_ext (w.port.build.tail.trans (congrArg (nerve.{u}.map (zero n).op) e.symm))
  intro i t p
  rw [row_pull,w.seen,row_pull,single (Cell.pushed (zero n) p)]
  change (w.line (bump i)).app t (start p) = track d t
  rw [← ins_start,line_ins,w.low]

theorem realize_display : Out.display w.realize = w := by
  apply Display.ext
  · rfl
  funext i
  apply NatTrans.ext
  funext t u
  change (row w.data (bump i)).app t (ins u.1 u.2) = _
  rw [w.seen]
  exact w.line_ins u.1 u.2
end Display

end Resolution
end GLCFoundations.Spaces.Subsets
