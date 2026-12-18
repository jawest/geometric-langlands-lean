import GLCSpaceBridgeMotion
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.SpaceBridge
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem
open Spaces (Kan)
variable {J : Type u} [SmallCategory J] {D : J ⥤ Ch k}
variable {K L S : SSet.{u+1}} {r : K ⟶ L} (c : EndCap r) {d : L ⟶ S}
variable {b y : ConeData d 0}
abbrev Out {d : L ⟶ S} (b y : ConeData d 0) := Right.space (S := under d) b y

def prism (x : (Out b y) _⦋n⦌) (a : Time n) : ConeData (r ≫ d) (n+1) :=
  motion c (clock a) x.val

theorem prism_natural (x : (Out b y) _⦋n⦌) (a : Time n) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (prism c x a).pull (Right.extend f) = prism c ((Out b y).map f.op x) (f ≫ a) := by
  rw [prism,motion_pull,clock_extend];rfl

theorem prism_target (x : (Out b y) _⦋n⦌) (a : Time n) :
    (prism c x a).pull (Right.tip n) = (Cocones.restrict r rfl).app _ y := by
  have p : ConeData.pull (Right.tip n) (d := d) x.val = y := x.property.2
  rw [prism,motion_pull,clock_tip,motion_end,p]

/-- The source is the entire prescribed comparison edge pulled along
the clock, independent of the outgoing simplex. -/
theorem prism_source (x : (Out b y) _⦋n⦌) (a : Time n) :
    (prism c x a).pull (Right.initial n) = (prepend c b).pull a := by
  have p : ConeData.pull (Right.initial n) (d := d) x.val = b.pull (down n) := x.property.1
  rw [prism,motion_pull,clock_initial,p,motion_leg]

theorem prism_one (x : (Out b y) _⦋n⦌) :
    prism c x (instant n 1) = (Cocones.restrict r rfl).app _ x.val := by
  rw [prism,clock_end,motion_end];rfl

theorem prism_zero (x : (Out b y) _⦋n⦌) :
    prism c x (instant n 0) = (prepend c y).pull (clock (instant n 0)) := by
  have p : ConeData.pull (Right.tip n) (d := d) x.val = y := x.property.2
  rw [prism,motion_erase,p,motion_leg]

theorem zero_prepend (b : ConeData d 0) : prepend c b = c.reach b := by
  apply ConeData.ext
  · rfl
  apply NatTrans.ext
  funext t x
  change S.map (reassoc t.unop.len 0).op _ = _
  rw [show reassoc t.unop.len 0 = Transfer.pair t.unop.len from by ext i : 3;rfl]
  rfl

end GLCFoundations.FilteredField.SpaceBridge
