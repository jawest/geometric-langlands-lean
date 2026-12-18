import GLCSpaceBridgeCylinder
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.SpaceBridge
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem
open Spaces (Kan)
variable {J : Type u} [SmallCategory J] {D : J ⥤ Ch k}

open MonoidalCategory
open Spaces.Straight (Hom)
open PathExtension (endpoint)
local notation "timeI" => EndpointPath.I
variable {K L : SSet.{u}} {F : J ⥤ SSet.{u}} {z : Cocone F} [IsFiltered J]

open SimplicialModule

variable (D)
abbrev atStage (A : Ch k) (i : J) := ((D ⋙ representable A).obj i).val
abbrev total (A : Ch k) := (image A D).pt.val
abbrev includeAt (A : Ch k) (i : J) : atStage D A i ⟶ total D A := (image A D).ι.app i
abbrev step (A : Ch k) {i j : J} (p : i ⟶ j) :
    atStage D A i ⟶ atStage D A j := (D ⋙ representable A).map p

omit [IsFiltered J] in
theorem square (i : J) :
    (plain A D).ι.app i ≫ (show (plain A D).pt ⟶ total D A from forward A D) = includeAt D A i :=
  leg_square _ _ _

/-- Every map of a finite simplicial parameter into the actual target
is homotopic to a stage map followed by the actual postcomposition leg. -/
theorem factor_space (a : PerfectNerve.Good A) (fin : Finite (Cell K)) (f : K ⟶ total D A) :
    ∃ i, ∃ g : K ⟶ atStage D A i, Hom f (g ≫ includeAt D A i) := by
  obtain ⟨v,_,H,l,r,_⟩ := based D a
  let u : (plain A D).pt ⟶ total D A := forward A D
  let b : total D A ⟶ (plain A D).pt := underlyingMap v
  have e : Hom (𝟙 (total D A)) (b ≫ u) := ⟨H,l,r⟩
  obtain ⟨i,g,t⟩ := factor (ordinary A D) fin (f ≫ b)
  have w := e.pre f
  rw [comp_id,← assoc,← t,assoc,show (plain A D).ι.app i ≫ u = _ from square D i] at w
  exact ⟨i,g,w⟩

theorem meet_space (a : PerfectNerve.Good A) (fin : Finite (Cell K)) {i j : J}
    (f : K ⟶ atStage D A i) (g : K ⟶ atStage D A j) :
    Hom (f ≫ includeAt D A i) (g ≫ includeAt D A j) ↔
    ∃ l, ∃ (p : i ⟶ l) (q : j ⟶ l), Hom (f ≫ step D A p) (g ≫ step D A q) := by
  obtain ⟨v,⟨H,r,s,_⟩,_⟩ := based D a
  let u : (plain A D).pt ⟶ total D A := forward A D
  let b : total D A ⟶ (plain A D).pt := underlyingMap v
  have e : Hom (𝟙 (plain A D).pt) (u ≫ b) := ⟨H,r,s⟩
  haveI : SSet.KanComplex (plain A D).pt := (collected A D).pt.kan
  constructor
  · intro h
    apply meet_path (ordinary A D) fin f g
    have d := e.pre (f ≫ (plain A D).ι.app i)
    have c := e.pre (g ≫ (plain A D).ι.app j)
    rw [comp_id,assoc,← assoc ((plain A D).ι.app i),show (plain A D).ι.app i ≫ u = _ from square D i] at d
    rw [comp_id,assoc,← assoc ((plain A D).ι.app j),show (plain A D).ι.app j ≫ u = _ from square D j] at c
    have m := h.post b
    rw [assoc,assoc] at m
    exact (d.trans m).trans c.symm
  rintro ⟨l,p,q,h⟩
  have m := h.post (includeAt D A l)
  have r (i : J) (p : i ⟶ l) : step D A p ≫ includeAt D A l = includeAt D A i := (image A D).w p
  rwa [assoc,assoc,r,r] at m

end GLCFoundations.FilteredField.SpaceBridge
