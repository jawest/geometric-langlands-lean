import GLCStraightEvaluate
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Straight
open CoherentNerve.Span (clock)
open EndpointPath (I run transpose run_pre run_transpose run_eval run_injective)
open PathExtension (endpoint)
open scoped Classical SSet.modelCategoryQuillen
variable {X Y P Q : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}
variable {Z : ℕ → SSet.{u}} {r : ∀ i, Z (i+1) ⟶ Z i}
variable {D E : ℕ ⥤ SSet.{u}} {c : Cocone D}
variable {q : Cocone E}

/-- Homotopy equivalence with actual interval homotopies in both directions. -/
def EquivMap (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, Hom (𝟙 _) (f ≫ g) ∧ Hom (𝟙 _) (g ≫ f)

theorem EquivMap.comp [SSet.KanComplex X] [SSet.KanComplex P]
    {f : X ⟶ Y} {g : Y ⟶ P} (a : EquivMap f) (b : EquivMap g) : EquivMap (f ≫ g) := by
  obtain ⟨s,hs,es⟩ := a
  obtain ⟨t,ht,et⟩ := b
  refine ⟨t ≫ s,hs.trans ?_,et.trans ?_⟩
  · exact (ht.pre f).post s
  exact (es.pre t).post g

theorem restrict_equiv {f : X ⟶ P} (h : EquivMap f) (Y : SSet.{u}) :
    EquivMap (Spaces.restrict f Y) := by
  have aux {U V : SSet.{u}} (f : U ⟶ V) (g : V ⟶ U)
      (e : Hom (𝟙 _) (f ≫ g)) :
      Hom (𝟙 _) (Spaces.restrict g Y ≫ Spaces.restrict f Y) := by
    obtain ⟨z,hz,ez⟩ := e
    refine ⟨vary (𝟙 _) z,?_,?_⟩
    · rw [vary_end,hz,Category.id_comp]
      apply read_inj
      rw [read,Spaces.restrict,MonoidalClosed.uncurry_pre,read,MonoidalClosed.uncurry_id_eq_ev]
      rfl
    rw [vary_end,ez,restrict_comp,Category.id_comp]
  obtain ⟨g,p,q⟩ := h
  exact ⟨Spaces.restrict g Y,aux _ _ q,aux _ _ p⟩

/-- The actual coherent sequence comparison is a simplicial homotopy
equivalence for any replacement with the given slides and relative lifts. -/
theorem Replacement.equivalence (R : Replacement D E) (hq : IsColimit q)
    (Y : SSet.{u}) [SSet.KanComplex Y] : EquivMap ((R.tracks q).compare Y) := by
  letI := families_kan E Y
  letI := internal_kan q.pt Y
  obtain ⟨s,H,hs,h0,h1,_⟩ := deformation hq R.mono Y
  have h : Hom (𝟙 _) (s ≫ includeMap q Y) := ⟨H,h0,h1⟩
  let p := pull R.p Y
  let f := (R.tracks q).compare Y
  have e : Hom (f ≫ p) (includeMap q Y) := R.compare_pull q Y
  refine ⟨p ≫ s,?_,R.reflect ?_⟩
  · have d := e.post s
    rw [hs,Category.assoc] at d
    exact d.symm
  exact (h.pre p).trans (e.pre (p ≫ s)).symm

theorem Replacement.equivalence_post (R : Replacement D E) (hq : IsColimit q)
    (Y : SSet.{u}) [SSet.KanComplex Y] {g : q.pt ⟶ X} (hg : EquivMap g) :
    EquivMap (((R.tracks q).post g).compare Y) := by
  letI := families_kan D Y
  letI := internal_kan X Y
  rw [Tracks.compare_post]
  exact (restrict_equiv hg Y).comp (R.equivalence hq Y)

end GLCFoundations.Spaces.Straight
