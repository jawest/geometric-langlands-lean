import GLCPerfTransfer

/-! # Lifting a whole coherent square from its four vertices -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PerfectNerve
open CoherentNerve CoherentNerve.Span CoherentNerve.Span.Under
open CoherentNerve.Right (arr)
variable {n m : ℕ} {X Y Z : SSet.{u}} {p : X ⟶ Y}
open MonoidalCategory Square ConeTrack

abbrev panel : SSet.{u} := Δ[1] ⊗ Δ[1]

theorem pair_ext {x y : panel.{u} _⦋0⦌}
    (a : x.1.down.toOrderHom 0 = y.1.down.toOrderHom 0)
    (b : x.2.down.toOrderHom 0 = y.2.down.toOrderHom 0) : x = y := by
  apply Prod.ext
  · apply ULift.ext
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    have t : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact t.symm ▸ a
  apply ULift.ext
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  have t : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact t.symm ▸ b

theorem four (z : panel.{u} _⦋0⦌) :
    z = panel.{u}.δ 1 (panel.{u}.δ 2 lower) ∨ z = panel.{u}.δ 0 (panel.{u}.δ 2 lower) ∨
    z = panel.{u}.δ 0 (panel.{u}.δ 2 upper) ∨ z = panel.{u}.δ 0 (panel.{u}.δ 0 lower) := by
  let w (i j : Fin 2) : panel.{u} _⦋0⦌ := (ULift.up (pt i),ULift.up (pt j))
  have h : ∃ i j, z = w i j := by
    refine ⟨z.1.down.toOrderHom 0,z.2.down.toOrderHom 0,?_⟩
    exact pair_ext rfl rfl
  obtain ⟨i,j,rfl⟩ := h
  fin_cases i <;> fin_cases j
  · left; exact pair_ext rfl rfl
  · right; right; left; exact pair_ext rfl rfl
  · right; left; exact pair_ext rfl rfl
  · right; right; right; exact pair_ext rfl rfl

theorem factor (P : X _⦋0⦌ → Prop) (d : Y ⟶ X)
    (h : ∀ z, P (d.app (op ⦋0⦌) z)) : ∃ a : Y ⟶ (full P).toSSet, a ≫ (full P).ι = d := by
  refine ⟨{ app := fun t y => ⟨d.app _ y,?_⟩
            naturality := ?_ },rfl⟩
  · intro j
    exact (congrArg P (FunctorToTypes.naturality _ _ d (pt j).op y)).mp (h _)
  intro t s θ
  funext z
  exact Subtype.ext (FunctorToTypes.naturality _ _ d θ z)

theorem lift_square (P : X _⦋0⦌ → Prop) (Q : Diagram X)
    (a : P (X.δ 1 (X.δ 2 (lo Q)))) (b : P (X.δ 0 (X.δ 2 (lo Q))))
    (c : P (X.δ 0 (X.δ 2 (hi Q)))) (d : P (X.δ 0 (X.δ 0 (lo Q)))) :
    ∃ R : Diagram (full P).toSSet, R ≫ (full P).ι = Q := by
  apply factor
  intro z
  rcases four z with rfl|rfl|rfl|rfl
  · rw [edge_face]; exact (congrArg (fun x => P (X.δ 1 x))
      (FunctorToTypes.naturality _ _ Q (SimplexCategory.δ 2).op lower)).mpr a
  · rw [edge_face]; exact (congrArg (fun x => P (X.δ 0 x))
      (FunctorToTypes.naturality _ _ Q (SimplexCategory.δ 2).op lower)).mpr b
  · rw [edge_face]; exact (congrArg (fun x => P (X.δ 0 x))
      (FunctorToTypes.naturality _ _ Q (SimplexCategory.δ 2).op upper)).mpr c
  · rw [edge_face]; exact (congrArg (fun x => P (X.δ 0 x))
      (FunctorToTypes.naturality _ _ Q (SimplexCategory.δ 0).op lower)).mpr d

end GLCFoundations.PerfectNerve
