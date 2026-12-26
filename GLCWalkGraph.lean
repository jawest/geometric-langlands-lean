import GLCEnvelopePoset
import GLCDirectTest

/-! The nerve of the walking isomorphism, with a relative contraction
onto any vertexwise choice of a sheet over a simplicial set. -/
open CategoryTheory Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.WalkChange
open CoherentNerve Cocones Assembly PathExtension EndpointPath
open FiniteSubcomplex
open CoherentNerve.Span (reverse turn)

def Walk : SSet.{u} where
  obj t := ULift.{u} (Fin (t.unop.len + 1) → Bool)
  map θ x := ULift.up (fun i => x.down (θ.unop.toOrderHom i))
  map_id _ := rfl
  map_comp _ _ := rfl

variable {K S : SSet.{u}}

def sheet (K : SSet.{u}) (b : Bool) : K ⟶ Walk where
  app _ _ := ULift.up (fun _ => b)
  naturality _ _ _ := rfl

def graph (f : K ⟶ Walk) : K ⟶ K ⊗ Walk where
  app t z := (z,f.app t z)
  naturality := by
    intro t s θ
    funext z
    exact Prod.ext rfl (congrFun (f.naturality θ) z)

def sweep (f : K ⟶ Walk) : reverse (K ⊗ Walk) ⊗ I ⟶ reverse (K ⊗ Walk) where
  app t z := (z.1.1,ULift.up (fun i =>
    if z.2.down.toOrderHom i.rev = 0 then (f.app t z.1.1).down i else z.1.2.down i))
  naturality := by
    intro t s θ
    funext z
    refine Prod.ext rfl (ULift.ext _ _ ?_)
    funext i
    let g := Right.arr θ.unop
    have e : f.app s (K.map (turn g).op z.1.1) =
        Walk.map (turn g).op (f.app t z.1.1) := congrFun (f.naturality _) _
    change (if z.2.down.toOrderHom (g.toOrderHom i.rev) = 0
      then (f.app s (K.map (turn g).op z.1.1)).down i else _) =
      (if z.2.down.toOrderHom ((g.toOrderHom i.rev).rev.rev) = 0 then _ else _)
    rw [Fin.rev_rev,e]
    rfl

def close (f : K ⟶ Walk) : Envelope.Closure (graph f) where
  r := { app := fun _ x => x.1, naturality := fun _ _ _ => rfl }
  back := rfl
  sweep := sweep f
  first := by
    intro t z
    refine Prod.ext rfl (ULift.ext _ _ ?_)
    funext i
    rfl
  last := by
    intro t z
    refine Prod.ext rfl (ULift.ext _ _ ?_)
    funext i
    rfl
  fixed := by
    intro t z a
    refine Prod.ext rfl (ULift.ext _ _ ?_)
    funext i
    change (if a.down.toOrderHom i.rev = 0 then (f.app t z).down i else (f.app t z).down i) = _
    split <;> rfl

end GLCFoundations.WalkChange
