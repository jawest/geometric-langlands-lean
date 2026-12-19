import GLCProbeBoundary
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Probe
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides)
open MonoidalCategory SpaceBridge
open CoherentNerve.Span (reverse clock)
open Cylinder (point route route_start route_end route_id advance fiber inside)
local notation "𝕀" => EndpointPath.I
variable {K L S M : SSet.{u+1}} {r : K ⟶ L} {d : L ⟶ S}
local notation "WW" => under (r ≫ d)
local notation "R" => Cocones.restrict (d := d) r rfl
variable {b y : ConeData d 0} {e : ConeData (r ≫ d) 1}
open Fixed (At SliceAt proj unpack unpack_map rev_rev)
open Reflection (reverse_face reverse_quasi)
open Spaces (push applyCone)
variable {T : SSet.{u+1}}

/-- Naturality for a cap on a restriction, with every mixed cell. -/
theorem mapped_reach (p : S ⟶ T) (c : EndCap r) (b : ConeData d 0) :
    applyCone p (c.reach b) = c.reach (applyCone p b) := by
  apply ConeData.ext
  · rfl
  apply NatTrans.ext
  funext t y
  exact congrFun (p.naturality (FieldStages.Weights.Telescope.Idem.Transfer.pair
    t.unop.len).op) (b.cells.app _ (c.add (n := t.unop.len) y))

def ImageTest (p : S ⟶ T) (r : K ⟶ L) (b : ConeData d 0)
    (q : ConeData (r ≫ d) 0) (e : ConeData (r ≫ d) 1) : Prop :=
  Tested (r := r) (applyCone p b) (applyCone p q) (applyCone p e)

/-- Every comparison out of a local colimit factors coherently through
the cap. No preservation by the functor on the window is required. -/
theorem probe [SSet.Quasicategory T] (p : S ⟶ T) (c : EndCap r)
    {q : ConeData (r ≫ d) 0} (hq : IsColimitVertex (r ≫ d) q)
    (s : (WW).δ 1 e = q) (t : (WW).δ 0 e = (R).app _ b) :
    ImageTest p r b q e := by
  unfold ImageTest
  have h := Assembly.anchored_of_initial hq
  obtain ⟨f,l,v⟩ := h.edge (c.baseCone d)
  obtain ⟨a,_,m,n⟩ := Assembly.Frame.triangle (B := WW) f e (c.reach b)
    (by rw [l]; exact h) (s.trans l.symm)
    (t.trans (c.reach_end b).symm) (v.trans (c.reach_start b).symm)
  let u := push p (r ≫ d)
  refine boundary c _ (applyCone p a) ?_ ?_ ?_
  · exact (congrFun (u.naturality (SimplexCategory.δ 0).op) a).symm.trans
      ((congrArg (u.app _) n).trans (mapped_reach p c b))
  · exact (congrFun (u.naturality (SimplexCategory.δ 1).op) a).symm.trans (congrArg (u.app _) m)
  exact (congrFun (u.naturality (SimplexCategory.δ 1).op) e).symm.trans (congrArg (u.app _) s)

open Windows (Bounds part)
open Spaces (push applyCone)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J] {A : Ch k}
  {i j : J} {g : shape J ⟶ ambient k} {w : ConeData g 0}

abbrev piece (g : shape J ⟶ ambient k) (i : Bounds J) := (part i).ι ≫ g

/-- Windows can have arbitrarily high flags, but each dimension is small. -/
theorem exists_piece (g : shape J ⟶ ambient k) (i : Bounds J) :
    ∃ q : ConeData (piece g i) 0, IsColimitVertex (piece g i) q := by
  apply Assembly.Union.Tower.small_colimit (piece g i)
  intro n
  let f : (part i : SSet).nonDegenerate n → (nerve J) _⦋n⦌ := fun x => x.val.val.down
  exact small_of_injective (f := f) fun _ _ e => Subtype.ext (Subtype.ext (ULift.ext _ _ e))

variable [IsFiltered J]

set_option maxHeartbeats 600000 in
theorem window_test (A : Ch k) (i : Bounds J) {q : ConeData (piece g i) 0}
    (hq : IsColimitVertex (piece g i) q) {a : ConeData (piece g i) 1}
    (s : (under (piece g i)).δ 1 a = q)
    (t : (under (piece g i)).δ 0 a = (restrict (part i).ι rfl).app _ w) :
    ImageTest (Spaces.toSpaces A) (part i).ι w q a := by
  letI := Spaces.quasicategory.{u}
  exact probe (S := ambient k) (T := Spaces.nerve.{u}) (r := (part i).ι) (d := g) (q := q) (b := w) (e := a) (Spaces.toSpaces A) (window_cap i.1 i.2).some hq s t

end GLCFoundations.FilteredField.Probe
