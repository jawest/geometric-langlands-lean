import GLCProjectorDiagram
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open SimplicialCategory HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem.Projector
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open PerfectNerve (Good)
variable {k : Type u} [Field k] {X Y : Ch k} {f : X ⟶ X}

open Transfer
variable (D : shape.{u+1} ⟶ PerfectNerve.nerve k)

def strictDiagram (hx : Good X) (a : Homotopy (f ≫ f) f) :
    shape.{u+1} ⟶ PerfectNerve.nerve k where
  app t b := ⟨(Idem.diagram (onModel f) (strict_square a)).app t b,
    fun _ => model_good hx⟩
  naturality := by
    intro i j θ
    funext b
    exact Subtype.ext (congrFun ((Idem.diagram (onModel f) (strict_square a)).naturality θ) b)

theorem strict_over (hx : Good X) (a : Homotopy (f ≫ f) f) :
    strictDiagram hx a ≫ incP k = Idem.diagram (onModel f) (strict_square a) := rfl

/-- For an actual supplied coherent diagram, compare the two perfect
colimits at a common apex and compare their legs by a chain homotopy.
This does not construct a natural transformation of diagrams. -/
theorem compare (hx : Good X) (e : (D ≫ incP k).app _ (extra star) = edge f) :
    let a := coherent_witness _ e
    ∃ (z : ConeData D 0) (w : ConeData (strictDiagram hx a) 0)
      (g : X ⟶ piece f) (l : model X ⟶ piece f),
      IsColimitVertex D z ∧ IsColimitVertex (strictDiagram hx a) w ∧
      z.tip = w.tip ∧ (incP k).app _ z.tip = Right.point (piece f) ∧
      (incP k).app _ (Transfer.leg star z) = edge g ∧
      (incP k).app _ (Transfer.leg star w) = edge l ∧
      Nonempty (Homotopy g (fieldCohomologyModelProjection X ≫ l)) := by
  let a := coherent_witness _ e
  obtain ⟨z,g,uz,_,tz,lg,⟨hg⟩⟩ := perfect_diagram D hx e
  obtain ⟨v,l,uv,tv,ll,r⟩ :=
    image_colimit (h := strict_square a) (canonical _ (strict_square a))
  have he : (incP k).app _ z.tip = v.tip := tz.trans tv.symm
  obtain ⟨w,uw,tw,ew⟩ := reflect (d := strictDiagram hx a) PerfectNerve.embedding v he uv
  have l' := (mappingGen_eq_iff k _ _).mp r
  exact ⟨z,w,g,l,uz,uw,tw.symm,tz,lg,
    (congrArg (Transfer.leg star) ew).trans ll,
    ⟨hg.trans (l'.some.symm.compLeft (fieldCohomologyModelProjection X))⟩⟩

end GLCFoundations.FieldStages.Weights.Telescope.Idem.Projector
