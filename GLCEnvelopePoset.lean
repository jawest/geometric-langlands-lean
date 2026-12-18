import GLCEnvelopeCovers
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex.Envelope
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly Cocones.Lifting
open FieldStages.Weights.Telescope.Ordinal
open SimplicialModule.Boundary
variable {n m : ℕ} {S K L E : SSet.{u}} {d : K ⟶ S}
open CoherentNerve.Span (reverse turn turn_turn turn_comp clock)
open Reflection (turn_face reverse_face)
open EndpointPath (I)

open Poset (shape)
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

def index (f : P →o Q) : shape P ⟶ shape Q where
  app _ x := ULift.up (x.down ⋙ f.monotone.functor)
  naturality _ _ _ := rfl

variable (f : P →o Q) (r : Q →o P)

def interpolate (a : ComposableArrows Q n) (t : I.{u+1} _⦋n⦌)
    (h : ∀ b, b ≤ f (r b)) : ComposableArrows Q n where
  obj i := if t.down.toOrderHom i.rev = 0 then f (r (a.obj i)) else a.obj i
  map {i j} l := homOfLE (by
    have u := t.down.toOrderHom.monotone (Fin.rev_le_rev.mpr (leOfHom l))
    have e := leOfHom (a.map l)
    split <;> split
    · exact f.monotone (r.monotone e)
    · rename_i a b
      exact (b (le_antisymm (u.trans a.le) (Fin.zero_le _))).elim
    · exact e.trans (h _)
    exact e)

def movie (h : ∀ a, a ≤ f (r a)) : reverse (shape Q) ⊗ I ⟶ reverse (shape Q) where
  app s x := ULift.up (interpolate f r (n := s.unop.len) x.1.down x.2 h)
  naturality := by
    intro s t θ
    funext z
    apply ULift.ext
    refine ComposableArrows.ext (fun i => ?_) (fun _ _ => Subsingleton.elim _ _)
    let g := Right.arr θ.unop
    change (if z.2.down.toOrderHom (g.toOrderHom i.rev) = 0 then _ else _) =
      (if z.2.down.toOrderHom ((g.toOrderHom i.rev).rev.rev) = 0 then _ else _)
    rw [Fin.rev_rev]
    rfl

def reflective (h : ∀ a, a ≤ f (r a)) (e : ∀ b, r (f b) = b) : Closure (index f) where
  r := index r
  back := by
    apply NatTrans.ext
    funext t z
    exact ULift.ext _ _ (ComposableArrows.ext (fun i => e (z.down.obj i))
      (fun _ _ => Subsingleton.elim _ _))
  sweep := movie f r h
  first := by
    intro t z
    refine ULift.ext _ _ (ComposableArrows.ext (fun i => ?_) (fun _ _ => Subsingleton.elim _ _))
    change (if (0 : Fin 2) = 0 then f (r (z.down.obj i)) else z.down.obj i) = _
    rw [if_pos rfl]
    rfl
  last := by
    intro t z
    refine ULift.ext _ _ (ComposableArrows.ext (fun i => ?_) (fun _ _ => Subsingleton.elim _ _))
    change (if (1 : Fin 2) = 0 then f (r (z.down.obj i)) else z.down.obj i) = _
    rw [if_neg (by decide : (1 : Fin 2) ≠ 0)]
  fixed := by
    intro t z a
    refine ULift.ext _ _ (ComposableArrows.ext (fun i => ?_) (fun _ _ => Subsingleton.elim _ _))
    change (if a.down.toOrderHom i.rev = 0 then f (r (f (z.down.obj i))) else _) = _
    rw [e]
    split <;> rfl

end GLCFoundations.FiniteSubcomplex.Envelope
