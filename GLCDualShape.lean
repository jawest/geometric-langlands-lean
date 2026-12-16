import GLCDualFinite

/-! # Finiteness of two simplices glued along a common subdiagram -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cones
open Right (arr)
open Span (reverse turn turn_comp turn_turn turn_id)
open Span.Under (RightInitial)
open Reflection (reverse_face reverse_quasi unreverse)
variable {m n p q : ℕ} {X Y K L S : SSet.{u}}


variable {P : SSet.{u}} {f g : K ⟶ (Δ[p] : SSet.{u})}
    {a b : (Δ[p] : SSet.{u}) ⟶ P}

theorem either_side (h : IsPushout f g a b) (z : P _⦋n⦌) :
    ∃ x : (Δ[p] : SSet.{u}) _⦋n⦌, a.app _ x = z ∨ b.app _ x = z := by
  let t := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌)
  obtain ⟨j,x,e⟩ := Types.jointly_surjective_of_isColimit (h.map t).isColimit z
  rcases j with _ | (⟨⟩ | ⟨⟩)
  · exact ⟨f.app _ x,Or.inl e⟩
  · exact ⟨x,Or.inl e⟩
  · exact ⟨x,Or.inr e⟩

theorem image_bound (x : (Δ[p] : SSet.{u}) _⦋n⦌)
    (hx : a.app _ x ∈ P.nonDegenerate n) : n < p+1 := by
  let v : Fin (n+1) → Fin (p+1) := x.down.toOrderHom
  have hinj : Function.Injective v := by
    cases n with
    | zero => exact fun {_ _} _ => Subsingleton.elim (α := Fin 1) _ _
    | succ n =>
      apply Classical.byContradiction
      intro h
      obtain ⟨i,y,e⟩ := SimplexCategory.eq_σ_comp_of_not_injective x.down h
      have e' : x = (Δ[p] : SSet.{u}).σ i (ULift.up y) := ULift.ext _ _ e
      rw [e'] at hx
      exact hx ((FunctorToTypes.naturality _ _ a (SimplexCategory.σ i).op (ULift.up y)).symm ▸
        P.σ_mem_degenerate i (a.app _ (ULift.up y)))
  have h := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at h
  omega

theorem shape_finite (h : IsPushout f g a b) : Finite (Σ n, P.nonDegenerate n) := by
  have bound (m : ℕ) (z : P.nonDegenerate m) : m < p+1 := by
    obtain ⟨x,e|e⟩ := either_side h z.val
    · exact image_bound (a := a) x (e.symm ▸ z.property)
    · exact image_bound (a := b) x (e.symm ▸ z.property)
  have levels (m : ℕ) : Finite (P _⦋m⦌) := by
    let D := (Δ[p] : SSet.{u}) _⦋m⦌
    haveI : Finite D := by
      apply Finite.of_injective (fun x : D => (x.down.toOrderHom : Fin (m+1) → Fin (p+1)))
      intro x y e
      exact ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ e))
    apply Finite.of_surjective (fun z : D × Bool => if z.2 then a.app _ z.1 else b.app _ z.1)
    intro z
    obtain ⟨x,e|e⟩ := either_side h z
    · exact ⟨(x,true),e⟩
    · exact ⟨(x,false),e⟩
  letI (m : ℕ) : Finite (P.nonDegenerate m) := by
    letI := levels m
    exact Finite.of_injective _ Subtype.val_injective
  exact Finite.of_surjective (fun z : Σ i : Fin (p+1), P.nonDegenerate i.val =>
    (⟨_,z.2⟩ : Σ n, P.nonDegenerate n)) (fun ⟨m,x⟩ => ⟨⟨⟨m,bound m x⟩,x⟩,rfl⟩)

end GLCFoundations.CoherentNerve.Cones
