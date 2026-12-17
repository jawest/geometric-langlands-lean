import GLCBridgeChart
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Bridge
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights (relabel)
open CoherentNerve.Span
open FieldStages.Weights.Sums (link casesHead)
open FieldStages.Weights.Telescope (spine generator meeting assemble assemble_gen spine_ext back_one both_left both_right upPath start finish)
open EndpointPath (I)
variable {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Kan.{u}} {i j : V.{u} n} {a : nerve.{u} _⦋n⦌}
variable {F : ℕ → Kan.{u}} {f : ∀ j, F j ⟶ F (j+1)}
variable {b d : Data f 0}
open CoherentNerve.Span.Under (pathFiber baseMap pathMap fixed pairPath pairPath_base pairPath_run path_ext)
open EndpointPath (run run_pre run_eval)
open PathExtension (endpoint)
open Straight (watch pack watch_pre watch_pack family_ext)
variable {P Q : SSet.{u}}

abbrev Time (n : ℕ) := I.{u+1} _⦋n⦌
def lit (τ : Time.{u} n) (p : (link i).obj t) (l : Fin (t.unop.len+1)) : Prop :=
  ∃ x : V.{u} n, bump x ∈ (p.obj l).I ∧ τ.down.toOrderHom x.down = 0

/-- The earliest marked vertex of a flag can move to the left.
Test for a zero, so that the resulting time is increasing. -/
def tick (τ : Time.{u} n) (p : (link i).obj t) : I.obj t :=
  SSet.stdSimplex.objMk ⟨fun l => if lit τ p l then 1 else 0,by
    intro a b e
    dsimp only
    split
    next h =>
      obtain ⟨x,hx,ex⟩ := h
      rw [if_pos (show lit τ p b from ⟨x,(p.map (homOfLE e)).1.1 hx,ex⟩)]
    exact Fin.zero_le _⟩

theorem tick_eq {v : V.{u} m} {σ : Time.{u} m} {τ : Time.{u} n}
    {p : (link i).obj t} {q : (link v).obj t} (h : ∀ l, lit τ p l ↔ lit σ q l) :
    tick τ p = tick σ q := by
  apply ULift.ext
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext l
  change (if lit τ p l then (1 : Fin 2) else 0) = if lit σ q l then 1 else 0
  rw [h]

theorem tick_join (τ : Time.{u} n) (p : (link i).obj t)
    (q : (paths (bump i) (bump j)).obj t) :
    tick τ (Right.join p q) = tick τ p := by
  apply tick_eq
  intro l
  constructor
  · rintro ⟨x,hx,e⟩
    rcases (show bump x ∈ (p.obj l).I ∨ bump x ∈ (q.obj l).I from hx) with h|h
    · exact ⟨x,h,e⟩
    exact ⟨i,(p.obj l).right,le_antisymm ((τ.down.toOrderHom.monotone
      (Fin.succ_le_succ_iff.mp ((q.obj l).left_le _ h))).trans e.le) (Fin.zero_le _)⟩
  exact fun ⟨x,hx,e⟩ => ⟨x,Or.inl hx,e⟩

theorem tick_push (θ : ⦋m⦌ ⟶ ⦋n⦌) {v : V.{u} m} (p : (link v).obj t) (τ : Time.{u} n) :
    tick (I.map θ.op τ) p = tick τ (Cell.pushed θ p) := by
  apply tick_eq
  intro l
  constructor
  · rintro ⟨x,hx,e⟩
    exact ⟨act θ x,(push_mem _ _ _ _).mpr ⟨x,hx,rfl⟩,e⟩
  rintro ⟨x,hx,e⟩
  obtain ⟨y,hy,rfl⟩ := (push_mem _ _ _ _).mp hx
  exact ⟨y,hy,e⟩

theorem tick_const (p : (link i).obj t) (j : Fin 2) :
    tick (clock (op ⦋n⦌) j) p = clock t j.rev := by
  apply ULift.ext
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext l
  change (if lit (clock _ j) p l then (1 : Fin 2) else 0) = j.rev
  fin_cases j
  · exact if_pos ⟨i,(p.obj l).right,rfl⟩
  exact if_neg fun ⟨_,_,h⟩ => (by decide : (1 : Fin 2) ≠ 0) h

end GLCFoundations.Spaces.Bridge
