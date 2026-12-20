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

/-- Countable directedness in the indexing universe, including the empty family. -/
def Bounds (I : Type u) [Preorder I] :=
  ∀ {R : Type u} [Countable R] (f : R → I), ∃ j, ∀ r, f r ≤ j

variable [Small.{u} (Rungs.Cell K)]

local instance small : Small.{u} (Window K) := ApexGlue.small_window

def Label (K : SSet.{u+1}) [Small.{u} (Rungs.Cell K)] := Shrink.{u} (Window K)
def index (K : SSet.{u+1}) [Small.{u} (Rungs.Cell K)] :
    Label K ≃ Window K := (equivShrink _).symm

instance order : PartialOrder (Label K) := PartialOrder.lift (index K) (index K).injective

theorem bounds [SSet.Quasicategory K] (h : Neighborhood.coneCondition K) : Bounds (Label K) := by
  intro R _ f
  obtain ⟨w,e⟩ := Neighborhood.upper h (index K ∘ f)
  refine ⟨(index K).symm w,fun r => ?_⟩
  change index K (f r) ≤ index K ((index K).symm w)
  rw [Equiv.apply_symm_apply]
  exact e r

theorem filtered {I : Type u} [Preorder I] (b : Bounds I) : IsFiltered I := by
  haveI : Nonempty I := ⟨(b (fun i : PEmpty.{u+1} => PEmpty.elim i)).choose⟩
  haveI : IsDirected I (· ≤ ·) := by
    constructor
    intro i j
    obtain ⟨l,e⟩ := b (fun z : ULift.{u} Bool => if z.down then i else j)
    exact ⟨l,e ⟨true⟩,e ⟨false⟩⟩
  infer_instance

def up : Label K ⥤ Window K where
  obj := index K
  map {i j} f := homOfLE (show i ≤ j from leOfHom f)

def down : Window K ⥤ Label K where
  obj := (index K).symm
  map {i j} f := homOfLE (by
    change index K ((index K).symm i) ≤ index K ((index K).symm j)
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact leOfHom f)

/-- Reindex all flags, including degenerate ones. -/
def labels : shape (Label K) ≅ Index K where
  hom := {
    app _ a := a.down ⋙ up
    naturality _ _ _ := funext (fun _ => ComposableArrows.ext (fun _ => rfl)
      (by intros; apply Subsingleton.elim)) }
  inv := {
    app _ a := ULift.up (a ⋙ down)
    naturality _ _ _ := funext (fun _ => ULift.ext _ _
      (ComposableArrows.ext (fun _ => rfl) (by intros; apply Subsingleton.elim))) }
  hom_inv_id := by
    apply NatTrans.ext
    funext t a
    exact ULift.ext _ _ (ComposableArrows.ext (fun _ => (index K).symm_apply_apply _)
      (by intros; apply Subsingleton.elim))
  inv_hom_id := by
    apply NatTrans.ext
    funext t a
    exact ComposableArrows.ext (fun _ => (index K).apply_symm_apply _)
      (by intros; apply Subsingleton.elim)

def shrinkCone {U V S : SSet.{u+1}} (e : U ≅ V) (D : V ⟶ S) :
    under D ≅ under (e.hom ≫ D) where
  hom := Cocones.restrict e.hom rfl
  inv := Cocones.restrict e.inv (by rw [e.inv_hom_id_assoc])
  hom_inv_id := by
    apply NatTrans.ext
    funext t y
    exact ConeData.ext rfl (e.inv_hom_id_assoc y.cells)
  inv_hom_id := by
    apply NatTrans.ext
    funext t y
    exact ConeData.ext rfl (e.hom_inv_id_assoc y.cells)

abbrev smallCone {D : Index K ⟶ ambient k} (q : ConeData D 0) :
    ConeData (labels.hom ≫ D) 0 := (shrinkCone labels D).hom.app _ q

theorem smallInitial {D : Index K ⟶ ambient k} {q : ConeData D 0} (hq : IsColimitVertex D q) :
    IsColimitVertex (labels.hom ≫ D) (smallCone q) :=
  (Cones.initial_iff (shrinkCone labels D) q).mp hq

end GLCFoundations.ApexSplit
