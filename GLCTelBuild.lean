import GLCTelPanel

/-! Reconstruction from a leg at the second vertex and a track with the prescribed final end. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
open Sums
open PathExtension EndpointPath
variable {f : X ⟶ Y}
open scoped ZeroObject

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
        (ConeTrack.precomposition k (atPt a j) f) t) ((p.run j).app t d)).symm
    · exact (not_le_of_gt (show first _ < bump i from Fin.succ_pos _)
        (SimplicialThickening.Path.le (d.obj 0))).elim
    exact z.law b d

def make (h : Ends f p z) : Panel a f where
  val := (assembleRow p z h).build.val
  front := (edge_arrow ((ambient k).map (base n).op (assembleRow p z h).build.val)).symm.trans
    (congrArg edge (show CoherentNerve.arrow ((ambient k).map (base n).op
      (assembleRow p z h).build.val) = f from (eHomEquiv SSet).symm_apply_apply f))
  tail := by
    have e := congrArg ((ambient k).δ 0) (assembleRow p z h).build.tail
    change (ambient k).map (SimplexCategory.δ 0).op ((ambient k).map (SimplexCategory.δ 0).op _) = _ at e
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

end GLCFoundations.FieldStages.Weights.Telescope
