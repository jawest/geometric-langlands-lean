import GLCLegsArrow
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Legs
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (clock)
open SpaceBridge (Out)
open Overlap (Chart view seen cut)
open Matching (shrink)
open Assembly (Covers)
open FieldStages.Weights.Telescope.Ordinal (right_lifting)
open EndpointPath (I hold)
variable {X Y Z S K P : SSet.{u+1}} {n : ℕ} {t s : SimplexCategoryᵒᵖ}

abbrev two : SSet.{u+1} := Cocones.const (ULift.{u+1} (Fin 2))

def fixedSide : two.{u}.Subcomplex where
  obj _ x := x.down = 0
  map _ _ h := h

def pair (g v : X _⦋0⦌) : two ⟶ X where
  app t z := Cylinder.point (if z.down = 0 then g else v) t
  naturality i j φ := by
    funext z
    exact congrFun ((Assembly.constant two (if z.down = 0 then g else v)).naturality φ) z

variable {d : I ⟶ S} (b : ConeData d 0)

abbrev good := Matching.unit (X:=under d) b
abbrev rim := fixedSide.ι ≫ Assembly.constant two (good b)
abbrev prescribe (v : (Out (seen origin b) (seen origin b)) _⦋0⦌) :=
  pair ((cut origin b b).app _ (good b)) v
abbrev tips (v : (Out (seen origin b) (seen origin b)) _⦋0⦌) :=
  prescribe b v ≫ Maps.act (target _) (seen origin b) (seen origin b)

def chart (v : (Out (seen origin b) (seen origin b)) _⦋0⦌) :
    Chart (rim b) (tips b v) where
  dom := origin
  val := prescribe b v
  tipEq _ _ := rfl
  rel := by
    apply NatTrans.ext
    funext t z
    change Cylinder.point (if z.val.down = 0 then (cut origin b b).app _ (good b) else v) t = _
    rw [if_pos (show z.val.down = 0 from z.property)]
    exact (Assembly.point_map (cut origin b b) (good b) t).symm

theorem forced (v : (Out (seen origin b) (seen origin b)) _⦋0⦌)
    (w : Chart (rim b) (tips b v)) (l : last ∈ w.dom.obj _) :
    ∃ T : S _⦋2⦌, S.δ 2 T = b.cells.app _ last ∧ S.δ 0 T = v.val.tip ∧
      S.δ 1 T = b.cells.app _ last := by
  let z : two _⦋0⦌ := ULift.up (1 : Fin 2)
  obtain ⟨T,h,k,r⟩ := faces (w.val.app _ z) ⟨last,l⟩
  have e : (prescribe b v).app _ z = v := by
    change Cylinder.point (if (1 : Fin 2) = 0 then _ else v) _ = _
    rw [if_neg (by decide : (1 : Fin 2) ≠ 0),Assembly.point_zero]
  exact ⟨T,h,k.trans ((w.tipEq _ z).trans
    (congrArg (fun x : (Out (seen origin b) (seen origin b)) _⦋0⦌ => x.val.tip) e)),r⟩

end GLCFoundations.FilteredField.Legs
