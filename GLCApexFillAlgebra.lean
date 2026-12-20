import GLCApexFillSupport
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
universe u
namespace GLCFoundations.ApexFill
open scoped Classical
open CoherentNerve CoherentNerve.Cocones FilteredField
open SpaceBridge (Out)
open Overlap (Chart seen cut)
open Matching (shrink)
open Neighborhood (Window)
open EndpointPath (I hold)
open PathExtension (endpoint)
open CoherentNerve.Span (clock)
open ChosenFiniteProducts (toUnit)
variable {K S P X Y : SSet.{u+1}} {d : K ⟶ S} {b y : ConeData d 0}
  {A : P.Subcomplex} {U V W : K.Subcomplex}


open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open ApexSplit (R pr sec entry enter port stageUnion G Label index tested applied)
open Spaces.Straight (EquivMap Hom)
variable {k : Type u} [Field k] {T : Ch k} {D : K ⟶ ambient k}

open FieldStages.Weights.Telescope.Idem.Transfer (criterion)
open HomologicalComplex SimplicialCategory
open ApexSplit (smallCone smallInitial)

theorem split_iso {L M : Ch k} (f : L ⟶ M)
    (p : IsIso (Cylinder.classOf (ambient k) (edge f))) : IsIso (reduced f) := by
  have q := (Square.apex_quasiIso k (edge f)).mp p
  rw [arrow_edge] at q
  haveI c (i : ℤ) : IsIso ((reduced f).f i) := by
    rw [component]
    exact (quasiIsoAt_iff_isIso_homologyMap f i).mp ((quasiIso_iff f).mp q i)
  exact HomologicalComplex.Hom.isIso_of_components _

theorem pass {b z : ConeData D 0} (hb : IsColimitVertex D b)
    (hz : IsColimitVertex D z) (W : K.Subcomplex)
    (a : IsColimitVertex _ (seen W b)) : IsColimitVertex _ (seen W z) := by
  obtain ⟨m,s,t⟩ := Square.initial_edge hb z
  let r := Overlap.view D W
  have l : (under (W.ι ≫ D)).δ 1 (r.app _ m) = seen W b :=
    (FunctorToTypes.naturality _ _ r (SimplexCategory.δ 1).op m).symm.trans (congrArg (r.app _) s)
  have v : (under (W.ι ≫ D)).δ 0 (r.app _ m) = seen W z :=
    (FunctorToTypes.naturality _ _ r (SimplexCategory.δ 0).op m).symm.trans (congrArg (r.app _) t)
  exact (criterion a l v).mpr ((criterion hb s t).mp hz)

variable [Small.{u} (Rungs.Cell K)] [SSet.Quasicategory K] (h : Neighborhood.coneCondition K)

include h in
theorem support {b : ConeData D 0} (hb : IsColimitVertex D b)
    (c : Frequent (fun i : Window K => IsColimitVertex _ (seen i.val b))) :
    letI := ApexSplit.filtered (ApexSplit.bounds h); Supported (G D) := by
  letI := ApexSplit.filtered (ApexSplit.bounds h)
  obtain ⟨q,z,hq,hz,_⟩ := ApexGlue.field h D
  intro i
  obtain ⟨j,l,u⟩ := c (index K i)
  obtain ⟨r,rfl⟩ := (index K).surjective j
  refine ⟨r,⟨homOfLE (show i ≤ r from l)⟩,?_⟩
  have s := pass hb hz _ u
  have e := (criterion ((ApexNet.vertices D).initial _) (z.start (index K r)) (z.finish _)).mp s
  rw [z.over] at e
  have v : q.cells.app _ (ApexGlue.node (index K r)) =
      edge (Wide.inc (smallCone q) r) := (Wide.leg_exists (smallCone q) (FilteredField.vertex r)).choose_spec
  rw [v] at e
  haveI := split_iso _ e
  let t := ApexSplit.apexIso (smallInitial hq)
  have eq : FilteredField.leg (ApexSplit.strict (G D)) r =
      reduced (Wide.inc (smallCone q) r) ≫ t.inv := by
    rw [← ApexSplit.legs (smallInitial hq) r,assoc]
    exact (show _ = _ from (congrArg (fun g => FilteredField.leg (ApexSplit.strict (G D)) r ≫ g)
      t.hom_inv_id).trans (comp_id _)).symm
  rw [eq]
  infer_instance


end GLCFoundations.ApexFill
