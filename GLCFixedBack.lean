import GLCFixedTravel
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Fixed
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem
open Spaces (Kan)
variable {J : Type u} [SmallCategory J] {D : J ⥤ Ch k}
open SpaceBridge
open MonoidalCategory
open CoherentNerve.Span (reverse)
open Cylinder (point route route_start route_end route_id advance fiber inside revTime revMap)
local notation "𝕀" => EndpointPath.I

variable {W M : SSet.{u+1}} {q z : W _⦋0⦌}

theorem turnBack (k : 𝟙_ SSet ⟶ At (W := W) q z)
    (H : reverse M ⊗ 𝕀 ⟶ At (W := W) q z)
    (h : ∀ t x, H.app t (x,Span.clock t 1) = k.app t PUnit.unit) :
    ∃ (d : 𝟙_ SSet ⟶ Right.space (S := W) q z)
      (G : M ⊗ 𝕀 ⟶ Right.space (S := W) q z),
      (∀ t x, G.app t (x,Span.clock t 0) = d.app t PUnit.unit) ∧
       ∀ t x, G.app t (x,Span.clock t 1) = unpack (W := W) (H.app t (x,Span.clock t 0)) := by
  let d : 𝟙_ SSet ⟶ Right.space (S := W) q z := {
    app t _ := unpack (W := W) (k.app t PUnit.unit)
    naturality := by
      intro t s φ
      funext _
      have e : k.app s PUnit.unit = (At (W := W) q z).map (revMap φ) (k.app t PUnit.unit) :=
        congrFun (k.naturality (revMap φ)) PUnit.unit
      exact (congrArg (unpack (W := W)) e).trans
        ((unpack_map _ _).trans (by rw [rev_rev]; rfl)) }
  let G : M ⊗ 𝕀 ⟶ Right.space (S := W) q z := {
    app t x := unpack (W := W) (H.app t (x.1,revTime x.2))
    naturality := by
      intro t s φ
      funext x
      change unpack (W := W) (H.app s (M.map φ x.1,revTime (EndpointPath.I.map φ x.2))) = _
      rw [Cylinder.revTime_map]
      have e : (reverse M).map (revMap φ) x.1 = M.map φ x.1 :=
        congrArg (fun f => M.map f x.1) (rev_rev φ)
      rw [← e]
      refine (congrArg (unpack (W := W)) (congrFun (H.naturality (revMap φ))
        (x.1,revTime x.2))).trans ((unpack_map _ _).trans ?_)
      rw [rev_rev]
      rfl }
  exact ⟨d,G,fun t x => congrArg (unpack (W := W)) (h t x),fun _ _ => rfl⟩

theorem reverse_id (x : W _⦋0⦌) : (reverse W).σ 0 x = W.σ 0 x := by
  change W.map (Span.turn (SimplexCategory.σ 0)).op x = _
  rw [show Span.turn (SimplexCategory.σ (0 : Fin 1)) = SimplexCategory.σ 0 from
    by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _]
  rfl

end GLCFoundations.FilteredField.Fixed
