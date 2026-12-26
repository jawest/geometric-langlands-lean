import GLCTrackLast

/-! Choose an actual simplicial section with prescribed lifts at a
collection of distinct vertices. All degeneracies are forced. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.CoherentThree.Slice
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly
open CoherentNerve.Span (reverse turn clock)
open PathExtension EndpointPath
variable {S K E D : SSet.{u}} {p n m : ℕ}

open scoped Classical
universe v
variable {J : Type v} {q : E ⟶ S}

private theorem flat_map {t s : SimplexCategoryᵒᵖ} (a : S _⦋0⦌) (θ : t ⟶ s) :
    S.map θ (Cylinder.point a t) = Cylinder.point a s := by
  rw [Cylinder.point,Cylinder.point,← FunctorToTypes.map_comp_apply]
  rfl

private theorem flat_inj {t : SimplexCategoryᵒᵖ} {x y : S _⦋0⦌}
    (e : Cylinder.point x t = Cylinder.point y t) : x = y := by
  have h := congrArg (S.map (SimplexCategory.const ⦋0⦌ t.unop 0).op) e
  rw [flat_map,flat_map] at h
  have l (v : S _⦋0⦌) : Cylinder.point v (op ⦋0⦌) = v := by
    change S.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ by ext i : 3; exact Subsingleton.elim (α:=Fin 1) _ _,
      op_id,FunctorToTypes.map_id_apply]
  exact (l x).symm.trans (h.trans (l y))

theorem prescribe (h : Covers q) (v : J → E _⦋0⦌)
    (hv : Function.Injective (fun j => q.app _ (v j))) :
    ∃ s : S ⟶ E, s ≫ q = 𝟙 _ ∧ ∀ j, s.app _ (q.app _ (v j)) = v j := by
  let D : S.Subcomplex := {
    obj t x := ∃ j, x = Cylinder.point (q.app _ (v j)) t
    map := by
      rintro t r θ _ ⟨j,rfl⟩
      exact ⟨j,flat_map _ θ⟩ }
  have uniq {t} {x : S.obj t} (e : x ∈ D.obj t) {j : J}
      (r : x = Cylinder.point (q.app _ (v j)) t) : e.choose = j :=
    hv (flat_inj (e.choose_spec.symm.trans r))
  let a : Part q (𝟙 S) := {
    dom := D
    val := fun {t} _ e => Cylinder.point (v e.choose) t
    nat := by
      intro t r θ x e
      rw [flat_map,uniq (D.map θ e) ((congrArg (S.map θ) e.choose_spec).trans (flat_map _ θ))]
    lies := by
      intro t x e
      exact (congrFun (q.naturality (t.unop.const _ 0).op) (v e.choose)).trans e.choose_spec.symm }
  obtain ⟨s,l,r⟩ := a.extend (h.solves _)
  refine ⟨s,l,fun j => ?_⟩
  have f {X : SSet.{u}} (x : X _⦋0⦌) : Cylinder.point x (op ⦋0⦌) = x := by
    change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ by ext i : 3; exact Subsingleton.elim (α:=Fin 1) _ _,
      op_id,FunctorToTypes.map_id_apply]
  have e : q.app _ (v j) ∈ D.obj (op ⦋0⦌) := ⟨j,(f _).symm⟩
  refine (r _ _ e).trans ?_
  change Cylinder.point (v e.choose) _ = _
  rw [uniq e (j:=j) (f _).symm,f]

end GLCFoundations.FilteredField.CoherentThree.Slice
