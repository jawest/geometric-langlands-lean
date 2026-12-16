import GLCSquareVertices

/-! # Comparing simplicial squares by pairs of tetrahedra

For a fixed span glue along face 1 and vary the last two vertices.
For a fixed cospan glue along face 2 and vary the first two vertices.
The matching face includes the whole homotopy along the diagonal.
-/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite Simplicial
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.Square
open Cylinder CoherentNerve CoherentNerve.Span CoherentNerve.Span.Under CoherentNerve.Reflection
variable {S : SSet.{u}}

/-- An edge between cocones. -/
structure Post (Q R : Diagram S) (a b : S _⦋3⦌) : Prop where
  shared : S.δ 1 a = S.δ 1 b
  startL : S.δ 3 a = lo Q
  startR : S.δ 3 b = hi Q
  endL : S.δ 2 a = lo R
  endR : S.δ 2 b = hi R

/-- An edge between cones. -/
structure Pre (Q R : Diagram S) (a b : S _⦋3⦌) : Prop where
  shared : S.δ 2 a = S.δ 2 b
  startL : S.δ 1 a = lo Q
  startR : S.δ 1 b = hi Q
  endL : S.δ 0 a = lo R
  endR : S.δ 0 b = hi R

abbrev tip (a : S _⦋3⦌) := S.δ 0 (S.δ 0 a)
abbrev root (a : S _⦋3⦌) := S.δ 2 (S.δ 3 a)

theorem base_edge (a : S _⦋3⦌) : S.map (Span.base 1).op a = root a := by
  rw [show Span.base 1 = SimplexCategory.δ 2 ≫ SimplexCategory.δ 3 from
    by ext j : 3; fin_cases j <;> rfl,op_comp,FunctorToTypes.map_comp_apply]
  rfl

theorem tail_edge (a : S _⦋3⦌) : (reverse S).map (Span.base 1).op a = tip a := by
  rw [base_edge]
  unfold root
  rw [reverse_face,reverse_face]
  rfl

theorem shared_edge (a : S _⦋3⦌) : (reverse S).map (seam 1).op a = S.δ 2 a := by
  rw [seam_face]
  exact reverse_face (S := S) 1 a

variable {Q R : Diagram S} {a b : S _⦋3⦌} {f g : S _⦋1⦌}

theorem Post.edge (h : Post Q R a b) :
    ∃ e : (under (S.δ 2 (lo Q)) (S.δ 2 (hi Q))) _⦋1⦌,
      e.left = a ∧ e.right = b := by
  refine ⟨⟨a,b,?_,?_,?_⟩,rfl,rfl⟩
  · exact (base_edge a).trans (congrArg (S.δ 2) h.startL)
  · exact (base_edge b).trans (congrArg (S.δ 2) h.startR)
  erw [seam_face 1]
  exact h.shared

theorem Pre.edge (h : Pre Q R a b) :
    ∃ e : (over (S.δ 0 (lo R)) (S.δ 0 (hi R))) _⦋1⦌,
      e.left = a ∧ e.right = b :=
  ⟨⟨a,b,(tail_edge a).trans (congrArg (S.δ 0) h.endL),
    (tail_edge b).trans (congrArg (S.δ 0) h.endR),
    (shared_edge a).trans (h.shared.trans (shared_edge b).symm)⟩,rfl,rfl⟩

theorem target_tip (e : (under f g) _⦋1⦌) : (target f g).app _ e = tip e.left := by
  change S.map (tailBlock 1).op e.left = _
  rw [show tailBlock 1 = SimplexCategory.δ 0 ≫ SimplexCategory.δ 0 from
    by ext j : 3; fin_cases j <;> rfl,op_comp,FunctorToTypes.map_comp_apply]
  rfl

theorem initial_edge {x : S _⦋0⦌} (h : RightInitial x) (y : S _⦋0⦌) :
    ∃ e : S _⦋1⦌, S.δ 1 e = x ∧ S.δ 0 e = y := by
  let a := Ho.ofRight (X := S) (x := x) (y := y) ((h.2 y).choose.app (op ⦋0⦌) PUnit.unit)
  exact ⟨a.edge,a.src_eq,a.tgt_eq⟩

theorem post_exists (q : Starts Q f g) (r : Starts R f g) (h : IsPushout Q) :
    ∃ a b, Post Q R a b := by
  obtain ⟨e,h₁,h₀⟩ := initial_edge ((pushout_at q).mp h) (cocone r)
  refine ⟨e.left,e.right,?_,?_,?_,?_,?_⟩
  · have hs := e.shared
    erw [seam_face 1] at hs
    exact hs
  · exact (wing_face (1 : Fin 2) e.left).symm.trans (congrArg Joined.left h₁)
  · exact (wing_face (1 : Fin 2) e.right).symm.trans (congrArg Joined.right h₁)
  · exact (wing_face (0 : Fin 2) e.left).symm.trans (congrArg Joined.left h₀)
  exact (wing_face (0 : Fin 2) e.right).symm.trans (congrArg Joined.right h₀)

theorem terminal_edge {x : S _⦋0⦌} (h : IsFinalVertex x) (y : S _⦋0⦌) :
    ∃ e : S _⦋1⦌, S.δ 1 e = y ∧ S.δ 0 e = x := by
  obtain ⟨e,h₁,h₀⟩ := initial_edge (S := reverse S) (x := x) h y
  rw [reverse_face] at h₁ h₀
  exact ⟨e,h₀,h₁⟩

theorem pre_exists (q : Ends Q f g) (r : Ends R f g) (h : IsPullback R) :
    ∃ a b, Pre Q R a b := by
  obtain ⟨e,h₀,h₁⟩ := terminal_edge ((pullback_at r).mp h) (cone q)
  have u := ConeRotation.over_faces e 1
  have v := ConeRotation.over_faces e 0
  refine ⟨(show S _⦋3⦌ from e.left),(show S _⦋3⦌ from e.right),(shared_edge (S := S) e.left).symm.trans
    (e.shared.trans (shared_edge (S := S) e.right)),?_,?_,?_,?_⟩
  · exact u.1.symm.trans (congrArg Joined.left h₀)
  · exact u.2.symm.trans (congrArg Joined.right h₀)
  · exact v.1.symm.trans (congrArg Joined.left h₁)
  exact v.2.symm.trans (congrArg Joined.right h₁)

end GLCFoundations.Square
