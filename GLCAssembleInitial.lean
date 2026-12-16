import GLCAssembleInduction

/-! # Contractible outgoing right maps fill every boundary based at the initial vertex

Reverse the boundary and slice at its first vertex. Its new final vertex
is the original initial object. The last fiber is the reversed right
mapping space, so the original contraction supplies the required lifts.
-/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {n m : ℕ} {X Y B S P T : SSet.{u}}

open MonoidalCategory PathExtension EndpointPath
open Cylinder (Left Shrinks slice fiber point sides side side_eq)
variable {M E : SSet.{u}} {p : E ⟶ X} {k : X ⟶ Y} {x : X _⦋0⦌}

open Reflection
open Span (reverse)
open Span.Under (RightInitial)

def Shell.reverseFaces (w : Shell X n) : Shell (reverse X) n where
  face i := w.face i.rev
  compat := by
    cases n with
    | zero => trivial
    | succ n =>
      intro i j h
      simp only [reverse_face,Fin.rev_castSucc,Fin.rev_succ]
      exact (w.compat j.rev i.rev (Fin.rev_le_rev.mpr h)).symm

theorem opposite_end (a : X _⦋n+1⦌) :
    last (X := reverse X) (n := n+1) a = Shell.source X n a := by
  change X.map (Span.turn (SimplexCategory.const ⦋0⦌ ⦋n+1⦌ (Fin.last _))).op a = _
  apply congrArg (fun f : ⦋0⦌ ⟶ ⦋n+1⦌ => X.map f.op a)
  ext i : 3
  exact Fin.rev_last _

theorem anchored_of_initial (h : RightInitial x) : Anchored x := by
  letI := h.1
  constructor
  · intro z
    obtain ⟨p,_,_,_⟩ := h.2 z
    let a := p.app (op ⦋0⦌) PUnit.unit
    exact ⟨a.val,start_zero a,target_zero a⟩
  intro n w e z q
  let c := w.cone z e q
  let v := c.reverseFaces
  let r := v.start
  letI := reverse_quasi X
  have t : last (v.face 0) = x := by
    change last (X := reverse X) (c.face (0 : Fin (n+3)).rev) = _
    rw [opposite_end,Fin.rev_zero]
    exact e (Fin.last _)
  have u : Reflection.contracts (Cylinder.Inc (X := reverse X) r x) :=
    contracts_of_iso (mapsIso (S := reverse (reverse X)) (unreverse X) (x := x) (y := r) rfl rfl) (h.2 r)
  have m : (v.rest.map (Cylinder.out r)).Matches (v.face 0) := v.opposite_face
  obtain ⟨a,ha,ea⟩ := boundary_at_last (out_before r) v.rest _ m (by
    rw [t]
    exact extends_shrinks (Cylinder.out_left r) (Cylinder.forward _ _ u))
  have l := v.recover ha ea
  refine ⟨a.val,(Shell.cone_matches w z e q _).mp ?_⟩
  intro j
  have f := l j.rev
  rw [reverse_face,Fin.rev_rev] at f
  exact f.trans (congrArg c.face (Fin.rev_rev j))

end GLCFoundations.CoherentNerve.Cocones.Assembly
