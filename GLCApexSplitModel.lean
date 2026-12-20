import GLCApexGlueTest
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace GLCFoundations.ApexSplit
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones FilteredField
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides single)
open FilteredField.Windows (flat Batch)
open FilteredField.Wide (objAt tip leg_exists post readPost)
open FieldStages (model)
open Neighborhood (Window)
open ApexNet (Index)
variable {k : Type u} [Field k] {X Y A B T : Ch k} {K : SSet.{u+1}}
  {n : ℕ} {d : K ⟶ ambient k}
variable {J : Type u} [SmallCategory J] {g : shape J ⟶ ambient k}

def strict (g : shape J ⟶ ambient k) : J ⥤ Ch k where
  obj i := model (Wide.stage g i)
  map f := reduced (Wide.along g f)
  map_id i := by
    ext1 n
    rw [component,Wide.unit,homologyMap_id]
    rfl
  map_comp f p := by
    ext1 n
    rw [component,comp_f,component,component,(Wide.pair g f p).some.homologyMap_eq,
      homologyMap_comp]

def split (w : ConeData g 0) : Cocone (strict g) where
  pt := model (tip w)
  ι := {
    app i := reduced (Wide.inc w i)
    naturality := by
      intro i j f
      change reduced (Wide.along g f) ≫ reduced (Wide.inc w j) =
        reduced (Wide.inc w i) ≫ 𝟙 _
      rw [comp_id]
      ext1 n
      rw [comp_f,component,component,component,(Wide.relation w f).some.homologyMap_eq,
        homologyMap_comp] }

variable [IsFiltered J] {w : ConeData g 0}
def piece (s : Cocone (strict g)) (n : ℤ) : Cocone (Wide.values g n) where
  pt := s.pt.X n
  ι := {
    app i := (s.ι.app i).f n
    naturality := by
      intro i j f
      change homologyMap (Wide.along g f) n ≫ (s.ι.app j).f n = (s.ι.app i).f n ≫ 𝟙 (s.pt.X n)
      refine Eq.trans ?_ (comp_id ((s.ι.app i).f n)).symm
      have e := congrArg (fun v => v.f n) (s.w f)
      change (reduced (Wide.along g f)).f n ≫ (s.ι.app j).f n = (s.ι.app i).f n at e
      rw [component] at e
      exact e }

def descend (hw : IsColimitVertex g w) (s : Cocone (strict g)) : model (tip w) ⟶ s.pt where
  f n := (Wide.classes hw n).desc (piece s n)
  comm' i j h := by
    apply (Wide.classes hw i).hom_ext
    intro x
    change homologyMap (Wide.inc w x) i ≫ (Wide.classes hw i).desc (piece s i) ≫ s.pt.d i j =
      homologyMap (Wide.inc w x) i ≫ (0 ≫ (Wide.classes hw j).desc (piece s j))
    rw [zero_comp,comp_zero,← assoc]
    have e := (Wide.classes hw i).fac (piece s i) x
    change homologyMap (Wide.inc w x) i ≫ _ = (s.ι.app x).f i at e
    rw [e]
    exact ((s.ι.app x).comm i j).trans (zero_comp)

/-- The strict comparison uses every actual transition and leg after reduction. -/
def ordinary (hw : IsColimitVertex g w) : IsColimit (split w) where
  desc := descend hw
  fac s i := by
    ext1 n
    change (reduced (Wide.inc w i) ≫ descend hw s).f n = _
    rw [comp_f,component]
    exact (Wide.classes hw n).fac (piece s n) i
  uniq s m h := by
    ext1 n
    apply (Wide.classes hw n).hom_ext
    intro i
    have e := congrArg (fun v => v.f n) (h i)
    change (reduced (Wide.inc w i)).f n ≫ m.f n = (s.ι.app i).f n at e
    rw [component] at e
    exact e.trans ((Wide.classes hw n).fac (piece s n) i).symm

end GLCFoundations.ApexSplit
