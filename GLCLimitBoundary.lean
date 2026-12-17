import GLCLimitCycles
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Compact
open scoped Classical
open CochainComplex CoherentNerve
variable {k : Type u} [Field k] {F : ℕ → Ch k} (f : ∀ j, F j ⟶ F (j+1))
local notation "K" => HomotopyCategory (Mod k) (ComplexShape.up ℤ)
local notation "Q" => HomotopyCategory.quotient (Mod k) (ComplexShape.up ℤ)
variable {X : HomotopyCategory (Mod k) (ComplexShape.up ℤ)}
variable {A B U V W : Ch k} (n : ℕ)
open HomologicalComplex
namespace Filtered
variable {ι : Type} {c : ComplexShape ι} {Y : ℕ ⥤ HomologicalComplex (Mod k) c}
  {t : Cocone Y} (h : IsColimit t) (d : ι)

include h in
theorem meet {i j : ℕ} (x : (Y.obj i).cycles d) (y : (Y.obj j).cycles d)
    (e : (cyclesMap (t.ι.app i) d).hom x = (cyclesMap (t.ι.app j) d).hom y) :
    ∃ l, ∃ (p : i ⟶ l) (q : j ⟶ l),
      (cyclesMap (Y.map p) d).hom x = (cyclesMap (Y.map q) d).hom y := by
  have w := congrArg (t.pt.iCycles d).hom e
  have r := (underlying d (t.ι.app i) x).symm.trans (w.trans (underlying d (t.ι.app j) y))
  obtain ⟨l,p,q,r⟩ := (Types.FilteredColimit.isColimit_eq_iff _ (level h d) (i := i) (j := j)
    (xi := ((Y.obj i).iCycles d).hom x) (xj := ((Y.obj j).iCycles d).hom y)).mp r
  exact ⟨l,p,q,(ModuleCat.mono_iff_injective ((Y.obj l).iCycles d)).mp inferInstance
    ((underlying d (Y.map p) x).trans (Eq.trans r (underlying d (Y.map q) y).symm))⟩

def cyclesColimit (h : IsColimit t) (d : ι) :
    IsColimit ((cyclesFunctor _ _ d).mapCocone t) := by
  let G := CategoryTheory.forget (Mod k)
  let R := Y ⋙ cyclesFunctor _ _ d
  letI := preservesSmallestFilteredColimits_of_preservesFilteredColimits (CategoryTheory.forget (Mod k))
  letI : ReflectsColimit R G := reflectsColimit_of_reflectsIsomorphisms _ _
  apply isColimitOfReflects G
  refine Nonempty.some ((Types.isColimit_iff_bijective_desc _).mpr ⟨?_,?_⟩)
  · intro x y
    obtain ⟨i,p,rfl⟩ := Types.Quot.jointly_surjective x
    obtain ⟨j,q,rfl⟩ := Types.Quot.jointly_surjective y
    intro e
    obtain ⟨l,g,b,w⟩ := meet h d (i := i) (j := j) p q e
    exact (Types.Quot.map_ι (F := R ⋙ G) (f := g) p).symm.trans
      ((congrArg (Types.Quot.ι (R ⋙ G) l) w).trans (Types.Quot.map_ι (F := R ⋙ G) (f := b) q))
  intro x
  obtain ⟨i,y,r⟩ := lift h d x
  exact ⟨Types.Quot.ι (R ⋙ G) i y,r⟩

abbrev H (k : Type u) [Field k] (c : ComplexShape ι) (d : ι) :=
  homologyFunctor (Mod k) c d

variable (s : Cocone (Y ⋙ H k c d))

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

theorem desc_fac (h : IsColimit t) (i : ℕ) :
    cyclesMap (t.ι.app i) d ≫ descendCycles d s h = (Y.obj i).homologyπ d ≫ s.ι.app i :=
  (cyclesColimit h d).fac (fromCycles d s) i

end Filtered

end GLCFoundations.FieldStages.Weights.Telescope.Compact
