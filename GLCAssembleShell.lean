import GLCJoinLiftTest

/-! # Boundary lifts and the operation of adjoining a prescribed zeroth face -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {n m : ℕ} {X Y B S P T : SSet.{u}}

def Adj (X : SSet.{u}) : (n : ℕ) → (Fin (n+2) → X _⦋n⦌) → Prop
  | 0, _ => True
  | n+1, w => ∀ (i j : Fin (n+2)), i ≤ j → X.δ i (w j.succ) = X.δ j (w i.castSucc)

structure Shell (X : SSet.{u}) (n : ℕ) where
  face : Fin (n+2) → X _⦋n⦌
  compat : Adj X n face

def Shell.Matches (w : Shell X n) (x : X _⦋n+1⦌) := ∀ j, X.δ j x = w.face j

def Shell.map (w : Shell X n) (p : X ⟶ Y) : Shell Y n where
  face j := p.app _ (w.face j)
  compat := by
    cases n with
    | zero => trivial
    | succ n =>
      intro i j h
      change Y.map _ (p.app _ _) = Y.map _ (p.app _ _)
      rw [← FunctorToTypes.naturality,← FunctorToTypes.naturality]
      exact congrArg (p.app _) (w.compat i j h)

theorem Shell.project (w : Shell X n) (p : X ⟶ Y) {x : X _⦋n+1⦌} (h : w.Matches x) :
    (w.map p).Matches (p.app _ x) := by
  intro j
  change Y.map _ (p.app _ _) = _
  rw [← FunctorToTypes.naturality]
  exact congrArg (p.app _) (h j)

/-- Boundary lifting in dimension zero and in every positive dimension. -/
structure Covers (p : X ⟶ Y) : Prop where
  point : Function.Surjective (p.app (op ⦋0⦌))
  lift : ∀ {n : ℕ} (w : Shell X n) (y : Y _⦋n+1⦌), (w.map p).Matches y →
    ∃ x, w.Matches x ∧ p.app _ x = y

theorem relative_fan {p : X ⟶ Y} (h : BeforeLast p)
    {i : Fin (n+3)} (hi : i < Fin.last (n+2)) (w : Fan X i)
    (y : Y _⦋n+2⦌) (e : (w.map p).Matches y) :
    ∃ x, w.Matches x ∧ p.app _ x = y := by
  obtain ⟨x,hx,px⟩ := h hi (Lifting.Horn.ofMap w.glue) y (fun j =>
    (e _ j.property).trans (congrArg (p.app _) (w.glue_face _ j.property).symm))
  exact ⟨x,fun j hj => (hx ⟨j,hj⟩).trans (w.glue_face j hj),px⟩

theorem lift_edge {p : X ⟶ Y} (h : BeforeLast p) (x : X _⦋0⦌)
    (y : Y _⦋1⦌) (e : Y.δ 1 y = p.app _ x) :
    ∃ a, X.δ 1 a = x ∧ p.app _ a = y := by
  let w : Lifting.Horn X (0 : Fin 2) := {
    face := fun _ => x
    compat := by
      intro i j l f g _
      rw [show f = g from by ext t : 3; exact Subsingleton.elim (α := Fin 1) _ _] }
  have m : (w.map p).Matches y := by
    rintro ⟨j,hj⟩
    fin_cases j
    · exact (hj rfl).elim
    exact e
  obtain ⟨a,t,u⟩ := h (by decide : (0 : Fin 2) < Fin.last 1) w y m
  exact ⟨a,t ⟨1,by decide⟩,u⟩

namespace Shell
variable (w : Shell (D X) n) (z : X _⦋n+1⦌)

abbrev source (X : SSet.{u}) (n : ℕ) : (D X) _⦋n⦌ → X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ ⦋n+1⦌ 0).op

def Based (a : X _⦋0⦌) := ∀ j, source X n (w.face j) = a

variable {a : X _⦋0⦌}

def cone (ha : w.Based a) (h : (w.map (drop X)).Matches z) : Shell X (n+1) where
  face := Fin.cases z w.face
  compat := by
    intro i j e
    induction i using Fin.cases with
    | zero => exact (h j).symm
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (not_le_of_gt i.succ_pos e).elim
      | succ j =>
        cases n with
        | zero =>
          fin_cases i; fin_cases j
          have u := (ha 1).trans (ha 0).symm
          unfold source at u
          rw [show SimplexCategory.const ⦋0⦌ ⦋0+1⦌ 0 = SimplexCategory.δ 1 from by
            ext t : 3; fin_cases t; rfl] at u
          exact u
        | succ n =>
          have t := w.compat i j (Fin.succ_le_succ_iff.mp e)
          rw [D_face,D_face] at t
          exact t

theorem cone_matches (ha : w.Based a) (h : (w.map (drop X)).Matches z) (x : X _⦋n+2⦌) :
    (w.cone z ha h).Matches x ↔ w.Matches x ∧ X.δ 0 x = z := by
  constructor
  · intro e
    refine ⟨fun j => ?_,e 0⟩
    rw [D_face]
    exact e j.succ
  rintro ⟨e,k⟩ j
  induction j using Fin.cases with
  | zero => exact k
  | succ j =>
    have u := e j
    rw [D_face] at u
    exact u

end Shell

end GLCFoundations.CoherentNerve.Cocones.Assembly
