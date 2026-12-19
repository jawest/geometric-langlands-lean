import GLCRayPull
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Ray
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
open scoped Classical SSet.modelCategoryQuillen
open Straight
variable {X Y P Q : SSet.{u}} {t s : SimplexCategoryᵒᵖ}
variable {D E : ℕ ⥤ SSet.{u}}

/-- The endpoints in the homotopy direction are strict and projected.
The other two sides must literally agree across successive cells. -/
structure Tiles (R : Split D E) (q : Cocone E) (b : Tracks D q.pt) where
  w : ∀ i, (E.obj i ⊗ I) ⊗ I ⟶ q.pt
  zero : ∀ i, turn _ 0 ≫ w i = fst _ ≫ q.ι.app i
  one : ∀ i, turn _ 1 ≫ w i = R.p.app i ▷ I ≫ b.atStep i
  glue : ∀ i, endpoint _ 1 ≫ w i = step E i ▷ I ≫ endpoint _ 0 ≫ w (i+1)

variable {R : Split D E} {q : Cocone E} {b : Tracks D q.pt}

theorem Tiles.homotopy (T : Tiles R q b) (Y : SSet.{u}) :
    Hom (includeMap q Y) (b.compare Y ≫ pull R.p Y) := by
  let m : maps q.pt Y ⟶ maps q.pt Y := 𝟙 _
  let g (i) := varySquare m (T.w i)
  have e (i) : endpoint _ 1 ≫ g i = (endpoint _ 0 ≫ g (i+1)) ≫ tower E Y i := by
    unfold g
    rw [vary_col,vary_col,T.glue,tower,vary_restrict]
  let H := pack (Z := fun i => maps (E.obj i) Y) (tower E Y) g e
  have ew (i) : watch H i = g i := watch_pack _ _ _ _
  refine ⟨H,family_ext (fun i => ?_),family_ext (fun i => ?_)⟩
  · rw [watch_pre,ew]
    change turn _ 0 ≫ varySquare m _ = _
    have u := watch_include (c := q) (Y := Y) (𝟙 _) i
    rw [Category.id_comp] at u
    rw [vary_row,T.zero,vary_constant,u]
  rw [watch_pre,ew,watch_pull,Tracks.watch_compare,vary_restrict]
  change turn _ 1 ≫ varySquare m _ = _
  rw [vary_row,T.one]

theorem hom_transfer [SSet.KanComplex X] [SSet.KanComplex Y] {f g : X ⟶ Y}
    (e : Hom f g) (a : EquivMap g) : EquivMap f := by
  obtain ⟨i,h,l⟩ := a
  exact ⟨i,h.trans (e.symm.post i),l.trans (e.symm.pre i)⟩

theorem Tiles.transfer (T : Tiles R q b) (Y : SSet.{u}) [SSet.KanComplex Y]
    (e : EquivMap (b.compare Y)) : EquivMap (includeMap q Y) := by
  letI := internal_kan q.pt Y
  letI := families_kan E Y
  exact hom_transfer (T.homotopy Y) (e.comp (R.equivalent Y))

end GLCFoundations.Spaces.Ray
