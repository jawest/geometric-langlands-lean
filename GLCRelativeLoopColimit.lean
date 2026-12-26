import GLCRelativeLoopMap

/-! The ordinary filtered colimit of based right loop classes.
Only bounded finite-dimensional cohomology of the probe is needed.
All comparisons are induced by the actual simplicial maps. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.RightLoop
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
open CoherentNerve ConeTrack Moore
variable {k : Type u} [Field k] {A X Y : Ch k}

open FieldStages.Weights.Telescope.Compact (push push_id push_apply)
variable {J : Type u} [SmallCategory J] [IsFiltered J] (D : J ⥤ Ch k)

def classesFunctor (A : Ch k) : Ch k ⥤ Type (u+1) where
  obj X := Classes A X
  map b := induced b
  map_id X := by
    funext x
    apply (classify A X).injective
    exact (natural _ _).trans (congrArg (fun f => ModuleCat.Hom.hom f (classify A X x))
      (push_id 1 A X))
  map_comp {X Y Z} f g := by
    funext x
    change induced (f ≫ g) x = induced g (induced f x)
    apply (classify A Z).injective
    rw [natural,natural,natural,push_apply]

def loopColimit (a : PerfectNerve.Good A) :
    IsColimit ((classesFunctor A).mapCocone (colimit.cocone D)) := by
  let F := D ⋙ classesFunctor A
  apply Nonempty.some
  apply (Types.isColimit_iff_bijective_desc _).mpr
  constructor
  · intro x y
    obtain ⟨i,v,rfl⟩ := Types.Quot.jointly_surjective x
    obtain ⟨j,w,rfl⟩ := Types.Quot.jointly_surjective y
    intro e
    change induced (leg D i) v = induced (leg D j) w at e
    have l := congrArg (classify A (point D)) e
    rw [natural,natural] at l
    obtain ⟨t,p,q,b⟩ := mapping_meet D 1 a (i:=i) (j:=j) _ _ l
    have c : induced (D.map p) v = induced (D.map q) w := by
      apply (classify A _).injective
      rw [natural,natural,b]
    exact (Types.Quot.map_ι (F:=F) (f:=p) v).symm.trans
      ((congrArg (Types.Quot.ι F t) c).trans (Types.Quot.map_ι (F:=F) (f:=q) w))
  intro y
  obtain ⟨i,x,e⟩ := mapping_lift D 1 a (classify A (point D) y)
  refine ⟨Types.Quot.ι F i ((classify A (D.obj i)).symm x),?_⟩
  change induced (leg D i) _ = y
  apply (classify A _).injective
  rw [natural,Equiv.apply_symm_apply,e]

theorem name_eq (x y : Loops A X) : name x = name y ↔ Based x y :=
  ⟨fun e => Quotient.exact e,fun e => Quotient.sound e⟩

theorem meet (a : PerfectNerve.Good A) {i j : J}
    (x : Loops A (D.obj i)) (y : Loops A (D.obj j)) :
    Based (send (leg D i) x) (send (leg D j) y) ↔
    ∃ l, ∃ (p : i ⟶ l) (q : j ⟶ l), Based (send (D.map p) x) (send (D.map q) y) := by
  simp only [← name_eq]
  exact Types.FilteredColimit.isColimit_eq_iff _ (loopColimit D a)
    (i:=i) (j:=j) (xi:=name x) (xj:=name y)

theorem same (a : PerfectNerve.Good A) {i : J} (x y : Loops A (D.obj i)) :
    Based (send (leg D i) x) (send (leg D i) y) ↔
    ∃ l, ∃ p : i ⟶ l, Based (send (D.map p) x) (send (D.map p) y) := by
  simp only [← name_eq]
  exact Types.FilteredColimit.isColimit_eq_iff' (loopColimit D a) (i:=i) (name x) (name y)

theorem null_iff (a : PerfectNerve.Good A) {i : J} (x : Loops A (D.obj i)) :
    Based (send (leg D i) x) (unit A _) ↔
    ∃ l, ∃ p : i ⟶ l, Based (send (D.map p) x) (unit A _) := by
  simpa only [send_unit] using same D a x (unit A _)

end GLCFoundations.FilteredField.RightLoop
