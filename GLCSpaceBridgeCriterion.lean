import GLCSpaceBridgeImage
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.SpaceBridge
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem
open Spaces (Kan)
variable {J : Type u} [SmallCategory J] {D : J ⥤ Ch k}

open SimplicialModule
open FieldStages.Weights.Telescope.Compact.Reedy (BasedEquiv equivalence)
variable (A D)

abbrev plain := (forgetToSSet k).mapCocone (colimit.cocone (spaces D A))

def ordinary [IsFiltered J] : IsColimit (plain A D) := by
  letI := preservesSmallestFilteredColimits_of_preservesFilteredColimits (forget (ModuleCat.{u} k))
  letI : PreservesColimitsOfShape J (forgetToSSet k) := by
    apply preservesColimitsOfShape_of_evaluation
    intro j
    exact inferInstanceAs (PreservesColimitsOfShape J
      ((evaluation SimplexCategoryᵒᵖ (ModuleCat.{u} k)).obj j ⋙ forget (ModuleCat k)))
  exact isColimitOfPreserves (forgetToSSet k) (colimit.isColimit _)

/-- The ordinary filtered colimit, with its Kan structure and original legs. -/
abbrev collected : Cocone (D ⋙ representable A) := (bundle k).mapCocone (colimit.cocone (spaces D A))

abbrev forward : (collected A D).pt ⟶ (image A D).pt := underlyingMap (comparisonMap D A)

theorem leg_square (j : J) :
    (collected A D).ι.app j ≫ forward A D = (image A D).ι.app j :=
  congrArg underlyingMap (colimit.ι_desc ((maps A).mapCocone (colimit.cocone D)) j)

abbrev comparisonEdge := compare (collected A D) (image A D) (forward A D) (leg_square A D)

variable {A} [IsFiltered J]
theorem based (a : PerfectNerve.Good A) : BasedEquiv (comparisonMap D A) :=
  equivalence _ (fun n => (quasiIsoAt_iff_isIso_homologyMap _ n).mp
    ((quasiIso_iff _).mp (normalized_quasiIso D a) n))

theorem tip_witness (a : PerfectNerve.Good A) :
    Cylinder.Witness Spaces.nerve (edge (forward A D)) := by
  obtain ⟨v,⟨L,l,r,_⟩,⟨H,h,g,_⟩⟩ := based D a
  let f := forward A D
  let q : (image A D).pt ⟶ (collected A D).pt := underlyingMap v
  obtain ⟨x,u,w⟩ := Spaces.Subsets.hom_edge L (𝟙 (collected A D).pt) (f ≫ q) l r
  obtain ⟨y,s,t⟩ := Spaces.Subsets.hom_edge H (𝟙 (image A D).pt) (q ≫ f) h g
  obtain ⟨b,c,d⟩ := withPath_faces f q x w _ u
  obtain ⟨i,j,m⟩ := withPath_faces q f y t _ s
  refine ⟨_,_,b,j,c.trans i.symm,d.trans ?_,m.trans ?_⟩
  · exact (ConeRotation.identity_edge _).trans (congrArg (Spaces.nerve.σ 0) (qedge f).src_eq.symm)
  exact (ConeRotation.identity_edge _).trans (congrArg (Spaces.nerve.σ 0) (qedge f).tgt_eq.symm)

theorem change {K : SSet.{u+1}} {d e : K ⟶ Spaces.nerve.{u}}
    (r : d = e) (z : ConeData d 0) :
    IsColimitVertex d z ↔ IsColimitVertex e (Spaces.Subsets.asDiagram r z) := by
  subst e
  rfl

/-- The residual claim concerns just the strict colimit of the Kan diagram,
including its full coherent universal property. -/
theorem criterion (a : PerfectNerve.Good A) :
    IsColimitVertex (nerveDiagram D ≫ Spaces.toSpaces A) (actual A D) ↔
      IsColimitVertex (diagram (D ⋙ representable A)) (coneOf (collected A D)) := by
  rw [change (imageDiagram A D),imageCone]
  exact (transfer _ _ _ (leg_square A D) (tip_witness D a)).symm

end GLCFoundations.FilteredField.SpaceBridge
