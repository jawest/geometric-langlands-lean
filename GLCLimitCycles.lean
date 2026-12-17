import GLCLimitFailure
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

def erase {B : ℕ ⥤ Mod k} {s : Cocone B} (H : IsColimit s) :
    IsColimit ((CategoryTheory.forget (Mod k)).mapCocone s) := by
  letI := preservesSmallestFilteredColimits_of_preservesFilteredColimits (CategoryTheory.forget (Mod k))
  exact isColimitOfPreserves _ H

def level (h : IsColimit t) (d : ι) :
    IsColimit ((CategoryTheory.forget (Mod k)).mapCocone ((eval _ _ d).mapCocone t)) :=
  erase (isColimitOfPreserves _ h)

theorem underlying {R S : HomologicalComplex (Mod k) c} (b : R ⟶ S) (x : R.cycles d) :
    (S.iCycles d).hom ((cyclesMap b d).hom x) = (b.f d).hom ((R.iCycles d).hom x) :=
  congrArg (fun g => ModuleCat.Hom.hom g x) (cyclesMap_i b d)

theorem realize (R : HomologicalComplex (Mod k) c) (x : R.X d)
    (p : (R.d d (c.next d)).hom x = 0) : ∃ y, (R.iCycles d).hom y = x := by
  let a : ModuleCat.of k k ⟶ R.X d := ModuleCat.ofHom (LinearMap.toSpanSingleton k _ x)
  have w : a ≫ R.d d (c.next d) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (R.d d (c.next d)).hom (r • x) = 0
    rw [map_smul,p,smul_zero]
  refine ⟨(R.liftCycles a _ rfl w).hom 1,?_⟩
  have e := congrArg (fun g => ModuleCat.Hom.hom g 1) (R.liftCycles_i a _ rfl w)
  exact e.trans (one_smul k _)

include h
theorem lift (z : t.pt.cycles d) :
    ∃ i, ∃ y : (Y.obj i).cycles d, (cyclesMap (t.ι.app i) d).hom y = z := by
  obtain ⟨i,x,hx⟩ := Types.jointly_surjective_of_isColimit (level h d)
    ((t.pt.iCycles d).hom z)
  change ((t.ι.app i).f d).hom x = (t.pt.iCycles d).hom z at hx
  let j := c.next d
  let y := ((Y.obj i).d d j).hom x
  have hy : ((t.ι.app i).f j).hom y = ((t.ι.app i).f j).hom 0 := by
    rw [map_zero]
    have w := congrArg (fun g => ModuleCat.Hom.hom g x) ((t.ι.app i).comm d j)
    refine w.symm.trans ?_
    change (t.pt.d d j).hom (((t.ι.app i).f d).hom x) = 0
    rw [hx]
    exact congrArg (fun g => ModuleCat.Hom.hom g z) (t.pt.iCycles_d d j)
  obtain ⟨l,g,e⟩ := (Types.FilteredColimit.isColimit_eq_iff' (level h j) (i := i) y 0).mp hy
  change ((Y.map g).f j).hom y = ((Y.map g).f j).hom 0 at e
  rw [map_zero] at e
  obtain ⟨b,hb⟩ := realize d (Y.obj l) (((Y.map g).f d).hom x)
    ((congrArg (fun v => ModuleCat.Hom.hom v x) ((Y.map g).comm d j)).trans e)
  refine ⟨l,b,(ModuleCat.mono_iff_injective (t.pt.iCycles d)).mp inferInstance ?_⟩
  refine (underlying d (t.ι.app l) b).trans ?_
  rw [hb]
  exact (congrArg (fun v => ModuleCat.Hom.hom (HomologicalComplex.Hom.f v d) x)
    (t.w g)).trans hx
end Filtered

end GLCFoundations.FieldStages.Weights.Telescope.Compact
