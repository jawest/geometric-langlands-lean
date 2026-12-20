import GLCCommaFinalProjection
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 750000
noncomputable section
universe u
namespace GLCFoundations.CommaFinal
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly FilteredField
open CoherentNerve.Span (reverse clock turn)
open EndpointPath (I hold)
open PathExtension (endpoint)
open DirectFinal (Good contracted)
open Windows (Bounds part)
variable {J C D : Type u} [SmallCategory J] [SmallCategory C] [SmallCategory D]
  {S E : SSet.{u+1}} {t : SimplexCategoryᵒᵖ} {n m : ℕ}

open DirectFinal (detectSections coversOfSections)
variable (F : C ⥤ D) [IsFiltered C] [F.Final] [SSet.Quasicategory S] (d : shape D ⟶ S)

theorem noTop_realize (h : Capped.NoWeakTop C)
    (x : ConeData (act F ≫ d) 0) (hx : IsColimitVertex _ x) :
    ∃ y : ConeData d 0, IsColimitVertex d y ∧ y.tip = x.tip ∧
      ∃ z : ConeData (act F ≫ d) 1,
        (under (act F ≫ d)).δ 1 z = x ∧
        (under (act F ≫ d)).δ 0 z = (Cocones.restrict (act F) rfl).app _ y ∧ z.tip = S.σ 0 x.tip := by
  let g := proj F ≫ d
  let R := Cocones.restrict (d:=g) (act (upper F)) (e:=act F ≫ d) rfl
  obtain ⟨w,e⟩ := (coversOfSections (c:=g) (e:=act F ≫ d) (sector F h) rfl).point x
  have hw := (detectSections (d:=g) (e:=act F ≫ d) (sector F h) rfl w).mpr (by rwa [e])
  let y := (Cocones.restrict (d:=g) (base F) (e:=d) rfl).app _ w
  have hy : IsColimitVertex d y :=
    Capped.descend (proj F) (base F) rfl (slide F) (CommaFinal.fixed F) (start F) (finish F) (d:=d) (x:=w) hw
  obtain ⟨z,l,t,u⟩ := Capped.compare (d:=g) (slide F) (proj F ≫ base F)
    (over F d) (start F) (finish F) rfl w
  have a : y.tip = x.tip := congrArg ConeData.tip e
  refine ⟨y,hy,a,R.app _ z,?_,?_,u.trans (congrArg (S.σ 0) a)⟩
  · exact (congrFun (R.naturality (SimplexCategory.δ 1).op) z).symm.trans
      ((congrArg (R.app _) l).trans e)
  exact (congrFun (R.naturality (SimplexCategory.δ 0).op) z).symm.trans (congrArg (R.app _) t)

/-- Finality for a filtered ordinary source and an arbitrary coherent
diagram. The auxiliary product only supplies a fresh tip for each window. -/
theorem detect (x : ConeData d 0) :
    IsColimitVertex d x ↔ IsColimitVertex (act F ≫ d)
      ((Cocones.restrict (act F) rfl).app _ x) := by
  let G := CategoryTheory.Prod.fst C ℕ ⋙ F
  have a := noTop_iff G d (Capped.noTop C) x
  exact ⟨fun l => Capped.restrict_initial (act F ≫ d) (x:=(Cocones.restrict (act G) rfl).app _ x)
    (a.mp l),fun l => a.mpr (Stairs.time_initial (act F ≫ d) _ l)⟩

/-- A colimit of the restricted diagram lifts with exactly the same
apex and a comparison edge over its identity. -/
theorem realize (x : ConeData (act F ≫ d) 0) (hx : IsColimitVertex _ x) :
    ∃ y : ConeData d 0, IsColimitVertex d y ∧ y.tip = x.tip ∧
      ∃ z : ConeData (act F ≫ d) 1,
        (under (act F ≫ d)).δ 1 z = x ∧
        (under (act F ≫ d)).δ 0 z = (Cocones.restrict (act F) rfl).app _ y ∧ z.tip = S.σ 0 x.tip := by
  let G := CategoryTheory.Prod.fst C ℕ ⋙ F
  obtain ⟨y,a,t,z,l,r,h⟩ := noTop_realize G d (Capped.noTop C) _
    (Stairs.time_initial (act F ≫ d) x hx)
  let R := Cocones.restrict (d:=act G ≫ d) (Capped.atZero C) (e:=act F ≫ d) rfl
  exact ⟨y,a,t,R.app _ z,(congrFun (R.naturality (SimplexCategory.δ 1).op) z).symm.trans
    (congrArg (R.app _) l),(congrFun (R.naturality (SimplexCategory.δ 0).op) z).symm.trans
    (congrArg (R.app _) r),h⟩

omit [F.Final] in
theorem of_comma (h : ∀ y, IsFiltered (StructuredArrow y F)) (x : ConeData d 0) :
    IsColimitVertex d x ↔ IsColimitVertex (act F ≫ d)
      ((Cocones.restrict (act F) rfl).app _ x) := by
  letI := (CategoryTheory.Functor.final_iff_isFiltered_structuredArrow F).mpr h
  exact detect F d x

omit [F.Final] in
/-- An equivalent elementary test. The second clause requires a transition
in the image of the functor equalizing each pair into its image. -/
theorem of_equalizes (a : ∀ y, ∃ i, Nonempty (y ⟶ F.obj i))
    (e : ∀ {y : D} {i : C} (f g : y ⟶ F.obj i), ∃ j, ∃ l : i ⟶ j, f ≫ F.map l = g ≫ F.map l)
    (x : ConeData d 0) :
    IsColimitVertex d x ↔ IsColimitVertex (act F ≫ d)
      ((Cocones.restrict (act F) rfl).app _ x) := by
  letI := CategoryTheory.Functor.final_of_exists_of_isFiltered F a e
  exact detect F d x

theorem existence : Assembly.HasColimit d ↔ Assembly.HasColimit (act F ≫ d) := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨_,(detect F d x).mp h⟩
  rintro ⟨x,h⟩
  obtain ⟨y,k,_⟩ := realize F d x h
  exact ⟨y,k⟩

end GLCFoundations.CommaFinal
