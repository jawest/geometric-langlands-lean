import GLCCappedTower
import GLCBridgeSequential

/-! Coherent compactness along towers with internally capped stages. -/

open CategoryTheory Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 750000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Capped
open CoherentNerve CoherentNerve.Cocones Assembly Assembly.Union Tower
open Spaces (applyCone)
open FieldStages.Weights (Ch ambient)
open scoped FieldStages.Weights
open FieldStages.Weights.Telescope
variable {K S T : SSet.{u+1}} {d : K ⟶ S} {R : Tower K}

/-- Passing from preservation on stages to preservation on their union
only requires preservation of one actual ordinal cocone of the apexes. -/
theorem assemble [SSet.Quasicategory S] [SSet.Quasicategory T]
    (F : Steps R d) (p : S ⟶ T)
    (h : ∀ i, IsColimitVertex (R.part (d ≫ p) i) (applyCone p (F.x i)))
    {a : naturals ⟶ S} (e : inclusion ≫ a = F.seq)
    (v : ConeData a 0) (hv : IsColimitVertex a v)
    (hp : IsColimitVertex (a ≫ p) (applyCone p v)) :
    ∃ x : ConeData d 0, IsColimitVertex d x ∧ IsColimitVertex (d ≫ p) (applyCone p x) := by
  obtain ⟨z,hz,u,_⟩ := F.from_ordinal v hv e
  refine ⟨_,u,?_⟩
  rw [← union_image F p h z]
  apply ((image F p h).initial_iff_spine _).mp
  have w := (Ordinal.initial_iff (on_spine F p h e) (applyCone p v)).mp hp
  exact (congrArg (IsColimitVertex (image F p h).seq) (spine_image F p h e v z hz)).mpr w

variable {k : Type u} [Field k] {A : Ch k} {g : K ⟶ ambient k}

def Internal (R : Tower K) := ∀ i, Nonempty (EndCap (𝟙 (R.dom i : SSet)))

/-- No compatibility or strictness of the chosen internal cones is required.
We impose smallness only on the pieces used for the field-complex colimits. -/
theorem preserved (R : Tower K) (g : K ⟶ ambient k) (good : PerfectNerve.Good A)
    (hc : Internal R) (size : ∀ i j, Small.{u} ((R.dom i : SSet).nonDegenerate j)) :
    ∃ x : ConeData g 0, IsColimitVertex g x ∧
      IsColimitVertex (g ≫ Spaces.toSpaces A) (applyCone (Spaces.toSpaces A) x) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  letI := Spaces.quasicategory.{u}
  obtain ⟨F⟩ := R.steps g (fun i => small_colimit (R.part g i) (size i))
  exact assemble F (Spaces.toSpaces A) (fun i => absolute (d := R.part g i) (x := F.x i) (Spaces.toSpaces A) (hc i).some (F.initial i))
    F.on_spine (Coherent.chosen F.apices) (Coherent.universal F.apices)
    (Spaces.Bridge.sequential A F.apices good)

/-- The image of the given cocone is itself initial, for arbitrary
coherent targets in the Kan-space nerve. -/
theorem compact (R : Tower K) (good : PerfectNerve.Good A)
    (hc : Internal R) (size : ∀ i j, Small.{u} ((R.dom i : SSet).nonDegenerate j))
    {x : ConeData g 0} (hx : IsColimitVertex g x) :
    IsColimitVertex (g ≫ Spaces.toSpaces A) (applyCone (Spaces.toSpaces A) x) := by
  letI := Spaces.quasicategory.{u}
  obtain ⟨_,h,hp⟩ := preserved R g good hc size
  exact change _ h hx hp

end GLCFoundations.FilteredField.Capped
