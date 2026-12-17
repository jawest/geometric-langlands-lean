import GLCIdemTest
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
variable {k : Type u} [Field k] {X Y : Ch k} {p : X ⟶ X}
variable {n m : ℕ} {S K : SSet.{u}}

open PathExtension EndpointPath
/-- Evaluate the forward comma homotopy at an arbitrary structured
arrow. This gives an actual arrow to the marked successor. -/
theorem successor (a : Comma) : Nonempty (a ⟶ later.obj a) := by
  obtain ⟨H,h₀,h₁⟩ := comma_contraction.{0}.1
  let c : weight.{0} _⦋1⦌ := ULift.up ((Functor.const _).obj a)
  let b : I.{0} _⦋1⦌ := ULift.up (𝟙 _)
  have start : I.δ 1 b = Span.clock _ 0 := by
    apply ULift.ext
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i; fin_cases i; rfl
  have finish : I.δ 0 b = Span.clock _ 1 := by
    apply ULift.ext
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i; fin_cases i; rfl
  let v := (H.app (op ⦋1⦌) (c,b)).down
  have r : v.obj 0 = a := by
    have h := (congrFun (H.naturality (SimplexCategory.δ (1 : Fin 2)).op) (c,b)).symm.trans
      ((congrArg (fun j => H.app _ (weight.δ 1 c,j)) start).trans
        (congrFun (NatTrans.congr_app h₀ _) (weight.δ 1 c)))
    exact congrArg (fun t : weight.{0} _⦋0⦌ => t.down.obj 0) h
  have t : v.obj 1 = later.obj a := by
    have h := (congrFun (H.naturality (SimplexCategory.δ (0 : Fin 2)).op) (c,b)).symm.trans
      ((congrArg (fun j => H.app _ (weight.δ 0 c,j)) finish).trans
        (congrFun (NatTrans.congr_app h₁ _) (weight.δ 0 c)))
    exact congrArg (fun t : weight.{0} _⦋0⦌ => t.down.obj 0) h
  exact ⟨eqToHom r.symm ≫ v.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom t⟩

/-- Projecting that edge along the ordinal gives the compatibility
needed to append the same arrow to every simplex of the indexing nerve. -/
theorem common (a : Shape.star ⟶ Shape.star) : a ≫ e = e := by
  let c : Comma := StructuredArrow.mk (Y := 0) a
  obtain ⟨f⟩ := successor c
  have w := StructuredArrow.w f
  have h : index.map f.right = e := index_strict (Nat.lt_succ_self 0)
  rw [h] at w
  exact w

theorem size (i : ℕ) : Small.{u} (shape.{u+1}.nonDegenerate i) := by
  apply small_of_injective.{u} (f := fun x : shape.{u+1}.nonDegenerate i => x.val.down)
  intro x y h
  exact Subtype.ext (ULift.ext _ _ h)

end GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
