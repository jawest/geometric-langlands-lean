import GLCAssembleShell

/-! # Leading horns over a specified simplex and anchored boundary extensions -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {n m : ℕ} {X Y B S P T : SSet.{u}}

open Shell (source)
abbrev src (a : X _⦋1⦌) := X.δ 1 a

theorem source_zero (a : X _⦋1⦌) : source X 0 a = src a := by
  unfold source
  rw [show SimplexCategory.const ⦋0⦌ ⦋0+1⦌ 0 = SimplexCategory.δ 1 from by
    ext t : 3; fin_cases t; rfl]
  rfl

theorem source_map (p : X ⟶ Y) (x : (D X) _⦋n⦌) :
    source Y n (p.app _ x) = p.app _ (source X n x) :=
  (congrFun (p.naturality _) x).symm

theorem source_tail (x : X _⦋n+2⦌) :
    source X (n+1) x = source X n ((D X).δ 0 x) := by
  change _ = X.map _ (X.map (Span.shift (SimplexCategory.δ 0)).op _)
  rw [← FunctorToTypes.map_comp_apply,← op_comp]
  rfl

theorem first_edge (x : X _⦋n+2⦌) :
    source (D X) n x = X.map (Span.base n).op x := by
  change X.map (Span.shift (SimplexCategory.const ⦋0⦌ ⦋n+1⦌ 0)).op x = _
  rw [show Span.shift (SimplexCategory.const ⦋0⦌ ⦋n+1⦌ 0) = Span.base n from by
    ext i : 3; fin_cases i <;> rfl]

theorem source_drop (x : X _⦋n+2⦌) :
    source X n (X.δ 0 x) = X.δ 0 (X.map (Span.base n).op x) := by
  change X.map _ (X.map _ x) = X.map _ (X.map _ x)
  rw [← FunctorToTypes.map_comp_apply,← FunctorToTypes.map_comp_apply,← op_comp,← op_comp]
  apply congrArg (fun f : ⦋0⦌ ⟶ ⦋n+2⦌ => X.map f.op x)
  ext i : 3; fin_cases i; rfl

theorem source_diag (x : X _⦋n+2⦌) :
    source X n ((drop (D X)).app (op ⦋n⦌) x) = X.δ 1 (X.map (Span.base n).op x) := by
  rw [Span.Under.seam_app]
  change X.map _ (X.map _ x) = X.map _ (X.map _ x)
  rw [← FunctorToTypes.map_comp_apply,← FunctorToTypes.map_comp_apply,← op_comp,← op_comp]
  apply congrArg (fun f : ⦋0⦌ ⟶ ⦋n+2⦌ => X.map f.op x)
  ext i : 3; fin_cases i; rfl

/-- A boundary with an extra initial vertex. In degree one this asks
for an edge to each object. The other clause covers higher boundaries. -/
structure Anchored (x : X _⦋0⦌) : Prop where
  edge : ∀ z, ∃ a : X _⦋1⦌, src a = x ∧ X.δ 0 a = z
  fill : ∀ {n} (w : Shell (D X) n), w.Based x → ∀ z, (w.map (drop X)).Matches z →
    ∃ a, w.Matches a ∧ X.δ 0 a = z

namespace Shell
variable (w : Shell (D X) n) {x : X _⦋0⦌}

def openFront (hx : w.Based x) : Fan X (0 : Fin (n+3)) where
  face := Fin.cases (fun h => (h rfl).elim) (fun i _ => w.face i)
  overlap := by
    intro i j e hi _
    induction i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (not_le_of_gt i.succ_pos e).elim
      | succ j =>
        cases n with
        | zero =>
          fin_cases i; fin_cases j
          have u := (hx 1).trans (hx 0).symm
          rw [source_zero,source_zero] at u
          exact u
        | succ n =>
          have t := w.compat i j (Fin.succ_le_succ_iff.mp e)
          rw [D_face,D_face] at t
          exact t

theorem lift_front {p : X ⟶ S} (hp : BeforeLast p) (hx : w.Based x)
    (z : S _⦋n+2⦌) (h : (w.map (Dmap p)).Matches z) :
    ∃ a, w.Matches a ∧ p.app _ a = z := by
  have e : ((w.openFront hx).map p).Matches z := by
    intro j hj
    induction j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ j =>
      have u := h j
      rw [D_face] at u
      exact u
  obtain ⟨a,ha,eq⟩ := relative_fan hp (Fin.last_pos) _ _ e
  refine ⟨a,fun j => ?_,eq⟩
  rw [D_face]
  exact ha j.succ j.succ_ne_zero

theorem lift_second {p : X ⟶ S} (hp : BeforeLast p)
    (v : Shell (D (D X)) n) {a : X _⦋1⦌} (ha : v.Based a)
    (b : X _⦋n+2⦌) (hb : (v.map (Dmap (drop X))).Matches b)
    (z : S _⦋n+3⦌) (hz : (v.map (Dmap (Dmap p))).Matches z)
    (e : S.δ 0 z = p.app _ b) :
    ∃ u, v.Matches u ∧ X.δ 0 u = b ∧ p.app _ u = z := by
  let f := v.openFront ha
  have q : (f.map (drop X)).Matches b := by
    intro j hj
    induction j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ j =>
      have t := hb j
      rw [D_face] at t
      exact t
  have r : ((f.prepend b q).map p).Matches z := by
    intro j hj
    induction j using Fin.cases with
    | zero => exact e
    | succ j =>
      induction j using Fin.cases with
      | zero => exact (hj rfl).elim
      | succ j =>
        have t := hz j
        rw [Span.Under.wing_face] at t
        exact t
  obtain ⟨u,h,pu⟩ := relative_fan hp (Fin.succ_lt_succ_iff.mpr Fin.last_pos) _ _ r
  obtain ⟨g,d⟩ := (f.prepend_matches b q u).mp h
  refine ⟨u,fun j => ?_,d,pu⟩
  rw [D_face]
  exact g j.succ j.succ_ne_zero

end Shell
end GLCFoundations.CoherentNerve.Cocones.Assembly
