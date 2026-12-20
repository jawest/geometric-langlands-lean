import GLCApexNetTest
import GLCWideTest
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace GLCFoundations.ApexGlue
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones FilteredField
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides single)
open FilteredField.Windows (flat Batch)
open FilteredField.Wide (objAt tip leg_exists post readPost)
open Neighborhood (Window)
open ApexNet (Index)
variable {k : Type u} [Field k] {X Y A B T : Ch k} {K : SSet.{u+1}}
  {n : ℕ} {d : K ⟶ ambient k}

/-- The hypothesis used by small_colimit also makes all cells, the
whole subcomplex lattice and every flag small. -/
theorem small_cells (size : ∀ i, Small.{u} (K.nonDegenerate i)) : Small.{u} (Rungs.Cell K) := by
  letI := size
  letI operators (n m : ℕ) := Rungs.operators n m
  letI each (m : ℕ) : Small.{u} (K _⦋m⦌) := by
    let f : (Σ a : Rungs.Core K, (⦋m⦌ ⟶ ⦋a.1⦌)) → K _⦋m⦌ :=
      fun z => K.map z.2.op z.1.2.val
    apply small_of_surjective (f:=f)
    intro x
    obtain ⟨l,g,_,y,rfl⟩ := K.exists_nonDegenerate x
    exact ⟨⟨⟨l,y⟩,g⟩,rfl⟩
  unfold Rungs.Cell
  infer_instance

theorem small_window [Small.{u} (Rungs.Cell K)] : Small.{u} (Window K) := by
  apply small_of_injective (f:=fun W : Window K =>
    (fun z : Rungs.Cell K => z.2 ∈ W.val.obj (op ⦋z.1⦌)))
  intro W V h
  apply Subtype.ext
  ext t z
  exact iff_of_eq (congrFun h ⟨t.unop.len,z⟩)

theorem small_index [Small.{u} (Rungs.Cell K)] (i : ℕ) :
    Small.{u} ((Index K).nonDegenerate i) := by
  letI := small_window (K:=K)
  apply small_of_injective (f:=fun x : (Index K).nonDegenerate i => x.val.obj)
  intro x y h
  exact Subtype.ext (ComposableArrows.ext (congrFun h) (by intros; apply Subsingleton.elim))

theorem has_apex_colimit [Small.{u} (Rungs.Cell K)] (g : Index K ⟶ ambient k) :
    Assembly.HasColimit g := Assembly.Union.Tower.small_colimit g small_index

variable [Small.{u} (Rungs.Cell K)]

abbrev Slots (K : SSet.{u+1}) [Small.{u} (Rungs.Cell K)] := Finset (Shrink.{u} (Rungs.Cell K))

def panel (i : Slots K) : K.Subcomplex := Rungs.hull (i.image (equivShrink _).symm)

theorem nested : Monotone (panel (K:=K)) :=
  fun _ _ h => Rungs.hull_mono (Finset.image_mono _ h)

theorem covers (t) (x : K.obj t) : ∃ i : Slots K, x ∈ (panel i).obj t := by
  let a : Rungs.Cell K := ⟨t.unop.len,x⟩
  exact ⟨{equivShrink _ a},Rungs.member a (Finset.mem_image.mpr
    ⟨_,Finset.mem_singleton_self _,(equivShrink _).symm_apply_apply a⟩)⟩

def Caps (K : SSet.{u+1}) [Small.{u} (Rungs.Cell K)] :=
  ∀ i : Slots K, Nonempty (EndCap (panel i).ι)

theorem of_finite (f : Rungs.FiniteCones K) : Caps K :=
  fun _ => f (Rungs.finite_hull _) _

end GLCFoundations.ApexGlue
