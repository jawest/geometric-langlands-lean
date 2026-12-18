import GLCFilteredTuple
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J] [IsFiltered J]
variable {X Y A B : Ch k} {D : J ⥤ Ch k} {t : Cocone D}
open FieldStages (model vectors basis)
open FieldStages.Weights.Telescope.Compact (push pull encode encode_push)
local notation "Q" => HomotopyCategory.quotient (ModuleCat k) (ComplexShape.up ℤ)

open FieldStages.Weights.Telescope.Compact (sourceMap interchange)
variable (D) (n : ℕ)

theorem mapping_lift (a : PerfectNerve.Good A) (x : mappingHomology k n A (point D)) :
    ∃ i, ∃ y : mappingHomology k n A (D.obj i), (push n A (leg D i)).hom y = x := by
  obtain ⟨i,y,h⟩ := tuple_lift D (PerfectNerve.shifted a (n : ℤ)) (read n A _ x)
  refine ⟨i,(read n A _).symm y,(read n A _).injective ?_⟩
  funext v
  rw [read_push,Equiv.apply_symm_apply]
  exact h v

theorem mapping_meet (a : PerfectNerve.Good A) {i j : J}
    (x : mappingHomology k n A (D.obj i)) (y : mappingHomology k n A (D.obj j))
    (h : (push n A (leg D i)).hom x = (push n A (leg D j)).hom y) :
    ∃ l, ∃ (f : i ⟶ l) (g : j ⟶ l),
      (push n A (D.map f)).hom x = (push n A (D.map g)).hom y := by
  obtain ⟨l,f,g,q⟩ := tuple_meet D (PerfectNerve.shifted a (n : ℤ)) (i := i) (j := j)
    (read n A _ x) (read n A _ y) (by intro v; rw [← read_push,← read_push,h])
  refine ⟨l,f,g,(read n A _).injective ?_⟩
  funext v
  rw [read_push,read_push,q]

abbrev diagram (A : Ch k) := D ⋙ FieldStages.Weights.Telescope.Compact.homology n A
abbrev cone (A : Ch k) :=
  (FieldStages.Weights.Telescope.Compact.homology n A).mapCocone (colimit.cocone D)

def mapping_colimit (a : PerfectNerve.Good A) : IsColimit (cone D n A) := by
  let G := CategoryTheory.forget (ModuleCat.{u} k)
  let R := diagram D n A ⋙ G
  letI : ReflectsColimit (diagram D n A) G := reflectsColimit_of_reflectsIsomorphisms _ _
  apply isColimitOfReflects G
  refine Nonempty.some ((Types.isColimit_iff_bijective_desc _).mpr ⟨?_,?_⟩)
  · intro x y
    obtain ⟨i,p,rfl⟩ := Types.Quot.jointly_surjective x
    obtain ⟨j,q,rfl⟩ := Types.Quot.jointly_surjective y
    intro e
    obtain ⟨N,l,r,h⟩ := mapping_meet D n a (i := i) (j := j) p q e
    have w : R.map l p = R.map r q := h
    exact (Types.Quot.map_ι (F := R) (f := l) p).symm.trans
      ((congrArg (Types.Quot.ι R N) w).trans (Types.Quot.map_ι (F := R) (f := r) q))
  intro x
  obtain ⟨i,y,h⟩ := mapping_lift D n a x
  exact ⟨Types.Quot.ι R i y,h⟩

def comparison (a : PerfectNerve.Good A) :
    colimit (diagram D n A) ≅ mappingHomology k n A (point D) :=
  (colimit.isColimit _).coconePointUniqueUpToIso (mapping_colimit D n a)

theorem on_leg (a : PerfectNerve.Good A) (i : J) :
    colimit.ι (diagram D n A) i ≫ (comparison D n a).hom = push n A (leg D i) :=
  colimit.ι_desc (cone D n A) i

theorem natural (a : PerfectNerve.Good A) (b : PerfectNerve.Good B) (g : A ⟶ B) :
    colimMap (whiskerLeft D (sourceMap n g)) ≫ (comparison D n a).hom =
      (comparison D n b).hom ≫ pull n g (point D) := by
  apply colimit.hom_ext
  intro i
  rw [ι_colimMap_assoc,on_leg,← assoc,on_leg]
  exact (interchange n g (leg D i)).symm

end GLCFoundations.FilteredField
