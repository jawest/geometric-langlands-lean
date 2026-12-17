import GLCLimitBoundary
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

variable (s : Cocone (Y ⋙ H k c d))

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

theorem desc_on (h : IsColimit t) (i : ℕ) :
    homologyMap (t.ι.app i) d ≫ descend d s h = s.ι.app i := by
  erw [← cancel_epi ((Y.obj i).homologyπ d),← assoc,homologyπ_naturality,assoc,desc_pi,desc_fac]

/-- Sequential colimits of complexes commute with homology. -/
def homologyColimit (h : IsColimit t) (d : ι) :
    IsColimit ((H k c d).mapCocone t) where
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
end Filtered

end GLCFoundations.FieldStages.Weights.Telescope.Compact
