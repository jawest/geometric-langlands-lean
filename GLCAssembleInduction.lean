import GLCAssembleStep

/-! # Relative boundary extension by induction on dimension

Remove the leading vertex. Prescribing its image *and* the opposite
face gives the relative slice comparison. Only its last fiber is needed.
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

namespace Shell
variable (w : Shell E (n+1))

def start := source E n (w.face (0 : Fin (n+2)).succ)

theorem start_eq (j : Fin (n+2)) : source E n (w.face j.succ) = w.start := by
  induction j using Fin.cases with
  | zero => rfl
  | succ j =>
    have h := w.compat (0 : Fin (n+1)).succ j.succ (Fin.succ_le_succ_iff.mpr (Fin.zero_le j))
    cases n with
    | zero =>
      fin_cases j
      rw [source_zero,start,source_zero]
      exact h
    | succ n =>
      have e := congrArg (Cylinder.lead (X := E) (t := op ⦋n⦌)) h
      have a (i : Fin (n+2)) (x : E _⦋n+2⦌) :
          source E n (E.δ i.succ x) = source E (n+1) x := by
        rw [← D_face]
        exact Cylinder.lead_map _ _
      exact (a 0 _).symm.trans (e.trans (a j _))

def rest : Shell (Slice w.start) n where
  face j := ⟨w.face j.succ,w.start_eq j⟩
  compat := by
    cases n with
    | zero => trivial
    | succ n =>
      intro i j h
      apply Subtype.ext
      change (D E).δ i _ = (D E).δ j _
      rw [D_face,D_face]
      exact w.compat i.succ j.succ (Fin.succ_le_succ_iff.mpr h)

theorem opposite_face (j : Fin (n+2)) : E.δ j (w.face 0) = E.δ 0 (w.face j.succ) :=
  (w.compat 0 j (Fin.zero_le _)).symm

theorem recover {v : Slice w.start _⦋n+1⦌} (h : w.rest.Matches v)
    (e : E.δ 0 v.val = w.face 0) : w.Matches v.val := by
  intro j
  induction j using Fin.cases with
  | zero => exact e
  | succ j => exact (D_face j v.val).symm.trans (congrArg Subtype.val (h j))

variable {w} {z : X _⦋n+2⦌} (e : (w.map p).Matches z)

def base (e : (w.map p).Matches z) : Base p w.start _⦋n+1⦌ :=
  ⟨(w.face 0,⟨z,by
    have h := e (0 : Fin (n+2)).succ
    rw [← D_face] at h
    exact (source_tail z).trans ((congrArg (source X n) h).trans (source_map p (w.face _)))⟩),
    (e 0).symm⟩

theorem rest_matches (e : (w.map p).Matches z) :
    (w.rest.map (compare p w.start)).Matches (base e) := by
  intro j
  refine Subtype.ext (Prod.ext (w.opposite_face j) (Subtype.ext ?_))
  exact (D_face j z).trans (e j.succ)

end Shell

theorem boundary_at_last (hp : BeforeLast p) (w : Shell E n) (z : X _⦋n+1⦌)
    (e : (w.map p).Matches z) (h : Extends p (last z)) :
    ∃ v, w.Matches v ∧ p.app _ v = z := by
  induction n generalizing X E with
  | zero =>
    let u := w.face 1
    let b : Base p u _⦋0⦌ :=
      ⟨(w.face 0,⟨z,(source_zero _).trans (e 1)⟩),(e 0).symm⟩
    have q : (Cylinder.out _).app _ b.val.2 = last z := by
      change X.map (SimplexCategory.δ 0).op z = _
      apply congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => X.map f.op z)
      ext t : 3; fin_cases t; rfl
    obtain ⟨a,ha⟩ := Extends.point (step hp b (q.symm ▸ h))
    refine ⟨a.val,?_,congrArg (fun v : Base p u _⦋0⦌ => v.val.2.val) ha⟩
    intro j; fin_cases j
    · exact congrArg (fun v : Base p u _⦋0⦌ => v.val.1) ha
    exact (source_zero _).symm.trans a.property
  | succ n ih =>
    have t := last_base (Shell.base e)
    obtain ⟨a,ha,g⟩ := ih (compare_before hp w.start) w.rest _ (Shell.rest_matches e)
      (step hp _ (t.symm ▸ h))
    exact ⟨a.val,w.recover ha (congrArg (fun v : Base p w.start _⦋n+1⦌ => v.val.1) g),
      congrArg (fun v : Base p w.start _⦋n+1⦌ => v.val.2.val) g⟩

end GLCFoundations.CoherentNerve.Cocones.Assembly
