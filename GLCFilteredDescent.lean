import GLCFilteredBoundary
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J] [IsFiltered J]
variable {X Y A B : Ch k} {D : J ⥤ Ch k} {t : Cocone D}

variable {ι : Type} {c : ComplexShape ι} {Y : J ⥤ HomologicalComplex (ModuleCat.{u} k) c}
  {t : Cocone Y} (h : IsColimit t) (d : ι)
def cyclesColimit (h : IsColimit t) (d : ι) :
    IsColimit ((cyclesFunctor _ _ d).mapCocone t) := by
  let G := CategoryTheory.forget (ModuleCat.{u} k)
  let R := Y ⋙ cyclesFunctor _ _ d
  letI : ReflectsColimit R G := reflectsColimit_of_reflectsIsomorphisms _ _
  apply isColimitOfReflects G
  refine Nonempty.some ((Types.isColimit_iff_bijective_desc _).mpr ⟨?_,?_⟩)
  · intro x y
    obtain ⟨i,p,rfl⟩ := Types.Quot.jointly_surjective x
    obtain ⟨j,q,rfl⟩ := Types.Quot.jointly_surjective y
    intro e
    obtain ⟨l,g,b,w⟩ := cycle_meet h d (i := i) (j := j) p q e
    exact (Types.Quot.map_ι (F := R ⋙ G) (f := g) p).symm.trans
      ((congrArg (Types.Quot.ι (R ⋙ G) l) w).trans (Types.Quot.map_ι (F := R ⋙ G) (f := b) q))
  intro x
  obtain ⟨i,y,r⟩ := cycle h d x
  exact ⟨Types.Quot.ι (R ⋙ G) i y,r⟩

abbrev hom (k : Type u) [Field k] (c : ComplexShape ι) (d : ι) :=
  homologyFunctor (ModuleCat.{u} k) c d

variable (s : Cocone (Y ⋙ hom k c d))

def fromCycles : Cocone (Y ⋙ cyclesFunctor _ _ d) where
  pt := s.pt
  ι :=
    { app := fun i => (Y.obj i).homologyπ d ≫ s.ι.app i
      naturality := by
        intro i j g
        change cyclesMap (Y.map g) d ≫ (Y.obj j).homologyπ d ≫ _ = _ ≫ 𝟙 _
        rw [← assoc,← homologyπ_naturality,assoc,comp_id]
        exact congrArg (fun e => (Y.obj i).homologyπ d ≫ e) (s.w g) }

def descendCycles (h : IsColimit t) := (cyclesColimit h d).desc (fromCycles d s)

theorem desc_fac (h : IsColimit t) (i : J) :
    cyclesMap (t.ι.app i) d ≫ descendCycles d s h = (Y.obj i).homologyπ d ≫ s.ι.app i :=
  (cyclesColimit h d).fac (fromCycles d s) i

theorem boundaries (h : IsColimit t) (p : ι) :
    t.pt.toCycles p d ≫ descendCycles d s h = 0 := by
  apply (isColimitOfPreserves (eval _ _ p) h).hom_ext
  intro i
  have w : (t.ι.app i).f p ≫ t.pt.toCycles p d =
      (Y.obj i).toCycles p d ≫ cyclesMap (t.ι.app i) d := by
    erw [← cancel_mono (t.pt.iCycles d),assoc,assoc,cyclesMap_i,toCycles_i,← assoc,
      toCycles_i,Hom.comm]
  change (t.ι.app i).f p ≫ t.pt.toCycles p d ≫ descendCycles d s h = _ ≫ 0
  erw [← assoc,w,assoc,desc_fac,← assoc,toCycles_comp_homologyπ,zero_comp,comp_zero]

def descend (h : IsColimit t) : t.pt.homology d ⟶ s.pt :=
  (t.pt.homologyIsCokernel _ d rfl).desc
    (CokernelCofork.ofπ (descendCycles d s h) (boundaries d s h (c.prev d)))

theorem desc_pi (h : IsColimit t) :
    t.pt.homologyπ d ≫ descend d s h = descendCycles d s h :=
  (t.pt.homologyIsCokernel _ d rfl).fac
    (CokernelCofork.ofπ (descendCycles d s h) (boundaries d s h (c.prev d))) WalkingParallelPair.one

theorem desc_on (h : IsColimit t) (i : J) :
    homologyMap (t.ι.app i) d ≫ descend d s h = s.ι.app i := by
  erw [← cancel_epi ((Y.obj i).homologyπ d),← assoc,homologyπ_naturality,assoc,desc_pi,desc_fac]

/-- Small filtered colimits of complexes commute with homology. -/
def homologyColimit (h : IsColimit t) (d : ι) :
    IsColimit ((hom k c d).mapCocone t) where
  desc s := descend d s h
  fac s i := desc_on d s h i
  uniq s m e := by
    erw [← cancel_epi (t.pt.homologyπ d),desc_pi]
    apply (cyclesColimit h d).hom_ext
    intro i
    change cyclesMap (t.ι.app i) d ≫ t.pt.homologyπ d ≫ m =
      cyclesMap (t.ι.app i) d ≫ descendCycles d s h
    erw [← assoc,← homologyπ_naturality,assoc,desc_fac]
    exact congrArg (fun g => (Y.obj i).homologyπ d ≫ g) (e i)

end GLCFoundations.FilteredField
