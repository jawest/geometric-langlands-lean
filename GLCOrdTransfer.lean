import GLCOrdComparison
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Ordinal
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly Cocones.Lifting
open SimplicialModule.Boundary
variable {n m l : ℕ} {s t : SimplexCategoryᵒᵖ} {S K E : SSet.{u}}
variable {d : K ⟶ S} {i : Fin (n+3)}

variable {c : naturals ⟶ S} {e : spine ⟶ S}

/-- A cocone on the ordinal is universal exactly when its restriction
is universal. The contractions are in the full cocone spaces. -/
theorem initial_iff [SSet.Quasicategory S] (q : inclusion ≫ c = e) (x : (under c) _⦋0⦌) :
    IsColimitVertex c x ↔ IsColimitVertex e ((Cocones.restrict inclusion q).app _ x) := by
  have h := covers q
  constructor
  · intro a
    refine ⟨under_quasi _,fun y => ?_⟩
    obtain ⟨z,rfl⟩ := h.point y
    exact (h.right x z).down (a.2 z)
  intro a
  exact ⟨under_quasi _,fun y => (h.right x y).up (a.2 _)⟩

theorem colimit_iff [SSet.Quasicategory S] (q : inclusion ≫ c = e) :
    (∃ x, IsColimitVertex c x) ↔ ∃ x, IsColimitVertex e x := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨_,(initial_iff q x).mp h⟩
  rintro ⟨y,h⟩
  obtain ⟨x,rfl⟩ := (covers q).point y
  exact ⟨x,(initial_iff q x).mpr h⟩

open SimplicialCategory
variable {k : Type u} [Field k] {F : ℕ → Ch k} (f : ∀ j, F j ⟶ F (j+1))

theorem telescope_covers : Covers (forgetComposites f) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  exact covers (restriction f)

theorem telescope_colimit :
    ∃ x : (under (extended f)) _⦋0⦌, (forgetComposites f).app _ x = cocone f ∧
      IsColimitVertex (extended f) x :=
  ordinal_of_covers f (telescope_covers f)

/-- Choose the new higher simplices once. The original tracks and legs
are fixed by the lifting problem and require no such choice. -/
def chosen : (under (extended f)) _⦋0⦌ := (telescope_colimit f).choose

theorem chosen_restrict : (forgetComposites f).app _ (chosen f) = cocone f :=
  (telescope_colimit f).choose_spec.1

theorem universal : IsColimitVertex (extended f) (chosen f) :=
  (telescope_colimit f).choose_spec.2

theorem tip_eq : (chosen f).tip = Right.point (telescope f) := by
  have h := congrArg ConeData.tip (chosen_restrict f)
  exact h

abbrev adjacent (j : ℕ) : (ambient k) _⦋2⦌ :=
  (chosen f).cells.app _ (inclusion.app _ (generator j))

theorem same_triangle (j : ℕ) : adjacent f j = triangleAt f j :=
  congrFun (NatTrans.congr_app (congrArg ConeData.cells (chosen_restrict f)) _) (generator j)

theorem adjacent_faces (j : ℕ) :
    (ambient k).δ 2 (adjacent f j) = edge (f j) ∧
    (ambient k).δ 0 (adjacent f j) = edge (legMap f (j+1)) ∧
    (ambient k).δ 1 (adjacent f j) = edge (legMap f j) := by
  rw [same_triangle]
  exact Telescope.triangle_faces f j

end GLCFoundations.FieldStages.Weights.Telescope.Ordinal
