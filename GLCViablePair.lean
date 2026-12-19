import GLCViableTrack
import GLCViableMapped
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Viable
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
open Legs (OnBoundary)


open Legs (terminal last two fixedSide pair)
variable {d : I ⟶ S} {b y : ConeData d 0}

abbrev border (g : (Out b y) _⦋0⦌) := fixedSide.ι ≫ Assembly.constant two g
abbrev apex (g : (Out b y) _⦋0⦌) :=
  Assembly.constant two ((Maps.act (target d) b y).app _ g)
abbrev localPair (g : (Out b y) _⦋0⦌) (v : (Out (seen terminal b) (seen terminal y)) _⦋0⦌) :=
  pair ((cut terminal b y).app _ g) v

def chosen (g : (Out b y) _⦋0⦌) (v : (Out (seen terminal b) (seen terminal y)) _⦋0⦌)
    (e : g.val.tip = v.val.tip) : Chart (border g) (apex g) where
  dom := terminal
  val := localPair g v
  tipEq t x := by
    let p := Maps.act (target _) (seen terminal b) (seen terminal y)
    let l := if x.down = 0 then (cut terminal b y).app _ g else v
    have a : p.app _ l = (Maps.act (target d) b y).app _ g := by
      unfold l
      split
      · rfl
      exact Subtype.ext e.symm
    exact congrArg Subtype.val ((Assembly.point_map p l t).trans
      (congrArg (fun z : (Right.space b.tip y.tip) _⦋0⦌ => Cylinder.point z t) a))
  rel := by
    apply NatTrans.ext
    funext t z
    change Cylinder.point (if z.val.down = 0 then (cut terminal b y).app _ g else v) t = _
    rw [if_pos (show z.val.down = 0 from z.property)]
    exact (Assembly.point_map (cut terminal b y) g t).symm

def sample {g : (Out b y) _⦋0⦌} (u : Chart (border g) (apex g))
    (h : last ∈ u.dom.obj _) (i : Fin 2) : S _⦋2⦌ :=
  (u.val.app (op ⦋0⦌) (ULift.up i)).val.cells.app _ ⟨last,h⟩

theorem reads (g : (Out b y) _⦋0⦌) (v : (Out (seen terminal b) (seen terminal y)) _⦋0⦌)
    (e : g.val.tip = v.val.tip) :
    sample (chosen g v e) rfl 0 = g.val.cells.app _ last ∧
    sample (chosen g v e) rfl 1 = v.val.cells.app _ ⟨last,rfl⟩ := by
  let value (w : (Out (seen terminal b) (seen terminal y)) _⦋0⦌) :=
    w.val.cells.app _ ⟨last,rfl⟩
  constructor
  · exact congrArg value (Assembly.point_zero ((cut terminal b y).app _ g))
  exact congrArg value (Assembly.point_zero v)

theorem same {g : (Out b y) _⦋0⦌} {u w : Chart (border g) (apex g)} (e : u ≤ w)
    (h : last ∈ u.dom.obj _) (i : Fin 2) :
    sample w (e.1 _ h) i = sample u h i :=
  (e.2 _ (ULift.up i) _ last h _).symm

end GLCFoundations.FilteredField.Viable
