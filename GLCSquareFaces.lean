import GLCSquareComparison

/-! # The apex edge and both endpoint tests for a coherent comparison -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite Simplicial
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.Square
open Cylinder CoherentNerve CoherentNerve.Span CoherentNerve.Span.Under CoherentNerve.Reflection
variable {S : SSet.{u}} {Q R : Diagram S} {a b : S _⦋3⦌}

theorem Post.read (h : Post Q R a b) :
    let f := S.δ 2 (lo Q)
    let g := S.δ 2 (hi Q)
    ∃ e : (under f g) _⦋1⦌,
      (IsPushout Q ↔ RightInitial ((under f g).δ 1 e)) ∧
      (IsPushout R ↔ RightInitial ((under f g).δ 0 e)) ∧
      (target f g).app _ e = tip a := by
  obtain ⟨e,l,r⟩ := h.edge
  refine ⟨e,at_under _ ?_ ?_,at_under _ ?_ ?_,(target_tip e).trans (congrArg tip l)⟩
  · exact (wing_face (1 : Fin 2) e.left).trans ((congrArg (S.δ 3) l).trans h.startL)
  · exact (wing_face (1 : Fin 2) e.right).trans ((congrArg (S.δ 3) r).trans h.startR)
  · exact (wing_face (0 : Fin 2) e.left).trans ((congrArg (S.δ 2) l).trans h.endL)
  exact (wing_face (0 : Fin 2) e.right).trans ((congrArg (S.δ 2) r).trans h.endR)

theorem Pre.read (h : Pre Q R a b) :
    let f := S.δ 0 (lo R)
    let g := S.δ 0 (hi R)
    ∃ e : (over f g) _⦋1⦌,
      (IsPullback Q ↔ IsFinalVertex ((over f g).δ 1 e)) ∧
      (IsPullback R ↔ IsFinalVertex ((over f g).δ 0 e)) ∧
      (source f g).app _ e = root a := by
  obtain ⟨e,l,r⟩ := h.edge
  have u := ConeRotation.over_faces e 1
  have v := ConeRotation.over_faces e 0
  refine ⟨e,at_over _ ?_ ?_,at_over _ ?_ ?_,
    (ConeRotation.source_edge e).trans (congrArg (root (S := S)) l)⟩
  · exact u.1.trans ((congrArg (S.δ 1) l).trans h.startL)
  · exact u.2.trans ((congrArg (S.δ 1) r).trans h.startR)
  · exact v.1.trans ((congrArg (S.δ 0) l).trans h.endL)
  exact v.2.trans ((congrArg (S.δ 0) r).trans h.endR)

theorem Post.same_tip (h : Post Q R a b) : tip a = tip b := by
  have eq (t : S _⦋3⦌) : S.δ 0 (S.δ 1 t) = tip t :=
    congrFun (S.δ_comp_δ (i := (0 : Fin 3)) le_rfl) t
  rw [← eq,← eq,h.shared]

theorem Pre.same_root (h : Pre Q R a b) : root a = root b := by
  have eq (t : S _⦋3⦌) : root t = S.δ 2 (S.δ 2 t) :=
    congrFun (S.δ_comp_δ (i := (2 : Fin 3)) le_rfl) t
  rw [eq,eq,h.shared]

end GLCFoundations.Square
