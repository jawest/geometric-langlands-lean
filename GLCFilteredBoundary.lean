import GLCFilteredCycles
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J] [IsFiltered J]
variable {X Y A B : Ch k} {D : J ⥤ Ch k} {t : Cocone D}

variable {i j : J} (h : IsColimit t) (n : ℤ)

abbrev boundary (Y : Ch k) (n : ℤ) (x : Y.cycles n) :=
  ∃ b : Y.X (n-1), (Y.toCycles (n-1) n).hom b = x

theorem boundary_apply (f : X ⟶ Y) (b : X.X (n-1)) :
    (cyclesMap f n).hom ((X.toCycles (n-1) n).hom b) =
      (Y.toCycles (n-1) n).hom ((f.f (n-1)).hom b) :=
  congrArg (fun m => ModuleCat.Hom.hom m b) (FiniteSubcomplex.to_cycles f n (n-1))

include h
theorem primitive (x : t.pt.cycles n) (hx : boundary t.pt n x) :
    ∃ j, ∃ b : (D.obj j).X (n-1),
      (cyclesMap (t.ι.app j) n).hom (((D.obj j).toCycles (n-1) n).hom b) = x := by
  obtain ⟨w,rfl⟩ := hx
  obtain ⟨j,b,e⟩ := Types.jointly_surjective_of_isColimit (level h (n-1)) w
  exact ⟨j,b,(boundary_apply n (t.ι.app j) b).trans (congrArg _ e)⟩

theorem eventual_boundary (x : (D.obj i).cycles n) :
    boundary t.pt n ((cyclesMap (t.ι.app i) n).hom x) ↔
    ∃ l, ∃ f : i ⟶ l, boundary (D.obj l) n ((cyclesMap (D.map f) n).hom x) := by
  constructor
  · intro e
    obtain ⟨j,b,hb⟩ := primitive h n _ e
    obtain ⟨l,f,g,w⟩ := cycle_meet h n (i := i) (j := j) x _ hb.symm
    exact ⟨l,f,((D.map g).f (n-1)).hom b,(boundary_apply n (D.map g) b).symm.trans w.symm⟩
  rintro ⟨l,f,b,e⟩
  refine ⟨((t.ι.app l).f (n-1)).hom b,?_⟩
  erw [← boundary_apply n (t.ι.app l),e]
  change (cyclesMap (D.map f) n ≫ cyclesMap (t.ι.app l) n).hom x = _
  rw [← cyclesMap_comp,t.w]
  rfl

theorem boundary_meet (x : (D.obj i).X (n-1)) (y : (D.obj j).X (n-1))
    (e : (t.pt.toCycles (n-1) n).hom (((t.ι.app i).f _).hom x) =
      (t.pt.toCycles (n-1) n).hom (((t.ι.app j).f _).hom y)) :
    ∃ l, ∃ (f : i ⟶ l) (g : j ⟶ l),
      ((D.obj l).toCycles (n-1) n).hom (((D.map f).f _).hom x) =
      ((D.obj l).toCycles (n-1) n).hom (((D.map g).f _).hom y) := by
  erw [← boundary_apply n (t.ι.app i),← boundary_apply n (t.ι.app j)] at e
  obtain ⟨l,f,g,w⟩ := cycle_meet h n (i := i) (j := j) _ _ e
  exact ⟨l,f,g,by erw [← boundary_apply n (D.map f),← boundary_apply n (D.map g)];exact w⟩

end GLCFoundations.FilteredField
