import GLCEnvelopeTest
import GLCExactColimitHomology
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)

variable {k : Type u} [Field k] {J : Type u} [SmallCategory J] [IsFiltered J]
variable {X A B : Ch k} {D : J ⥤ Ch k} {t : Cocone D}
open FieldStages.Weights.Telescope.Compact.Filtered (underlying realize)
variable {ι : Type} {c : ComplexShape ι} {Y : J ⥤ HomologicalComplex (ModuleCat.{u} k) c}
  {q : Cocone Y} (h : IsColimit q) (d : ι)

def erase {B : J ⥤ ModuleCat.{u} k} {s : Cocone B} (H : IsColimit s) :
    IsColimit ((CategoryTheory.forget (ModuleCat.{u} k)).mapCocone s) :=
  isColimitOfPreserves _ H

def level (h : IsColimit q) (d : ι) :
    IsColimit ((CategoryTheory.forget (ModuleCat.{u} k)).mapCocone ((eval _ _ d).mapCocone q)) :=
  erase (isColimitOfPreserves _ h)

include h
theorem cycle (z : q.pt.cycles d) :
    ∃ i, ∃ y : (Y.obj i).cycles d, (cyclesMap (q.ι.app i) d).hom y = z := by
  obtain ⟨i,x,hx⟩ := Types.jointly_surjective_of_isColimit (level h d)
    ((q.pt.iCycles d).hom z)
  change ((q.ι.app i).f d).hom x = (q.pt.iCycles d).hom z at hx
  let j := c.next d
  let y := ((Y.obj i).d d j).hom x
  have hy : ((q.ι.app i).f j).hom y = ((q.ι.app i).f j).hom 0 := by
    rw [map_zero]
    have w := congrArg (fun g => ModuleCat.Hom.hom g x) ((q.ι.app i).comm d j)
    refine w.symm.trans ?_
    change (q.pt.d d j).hom (((q.ι.app i).f d).hom x) = 0
    rw [hx]
    exact congrArg (fun g => ModuleCat.Hom.hom g z) (q.pt.iCycles_d d j)
  obtain ⟨l,g,e⟩ := (Types.FilteredColimit.isColimit_eq_iff' (level h j) (i := i) y 0).mp hy
  change ((Y.map g).f j).hom y = ((Y.map g).f j).hom 0 at e
  rw [map_zero] at e
  obtain ⟨b,hb⟩ := realize d (Y.obj l) (((Y.map g).f d).hom x)
    ((congrArg (fun v => ModuleCat.Hom.hom v x) ((Y.map g).comm d j)).trans e)
  refine ⟨l,b,(ModuleCat.mono_iff_injective (q.pt.iCycles d)).mp inferInstance ?_⟩
  refine (underlying d (q.ι.app l) b).trans ?_
  rw [hb]
  exact (congrArg (fun v => ModuleCat.Hom.hom (HomologicalComplex.Hom.f v d) x)
    (q.w g)).trans hx

theorem cycle_meet {i j : J} (x : (Y.obj i).cycles d) (y : (Y.obj j).cycles d)
    (e : (cyclesMap (q.ι.app i) d).hom x = (cyclesMap (q.ι.app j) d).hom y) :
    ∃ l, ∃ (p : i ⟶ l) (q : j ⟶ l),
      (cyclesMap (Y.map p) d).hom x = (cyclesMap (Y.map q) d).hom y := by
  have w := congrArg (q.pt.iCycles d).hom e
  have r := (underlying d (q.ι.app i) x).symm.trans (w.trans (underlying d (q.ι.app j) y))
  obtain ⟨l,p,v,r⟩ := (Types.FilteredColimit.isColimit_eq_iff _ (level h d) (i := i) (j := j)
    (xi := ((Y.obj i).iCycles d).hom x) (xj := ((Y.obj j).iCycles d).hom y)).mp r
  exact ⟨l,p,v,(ModuleCat.mono_iff_injective ((Y.obj l).iCycles d)).mp inferInstance
    ((underlying d (Y.map p) x).trans (Eq.trans r (underlying d (Y.map v) y).symm))⟩


end GLCFoundations.FilteredField
