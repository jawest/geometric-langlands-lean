import GLCRungsRay
import GLCRungsDeform
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.Rungs
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly Assembly.Union Tower
open FilteredField
open FieldStages.Weights.Telescope (naturals inclusion generator spine_ext assemble_gen)
variable {K S : SSet.{u+1}} {n m l : ℕ}

/-- The auxiliary shapes and all compatible choices are made once,
before picking a diagram or a target quasicategory. -/
structure Resolution (K : SSet.{u+1}) where
  T : Tower (colored K)
  small : ∀ i, Finite (Core (T.dom i : SSet))
  c : ∀ i, EndCap (𝟙 (T.dom i : SSet))
  norm : ∀ i, ChartColimit.Normal (c i)
  path : naturals ⟶ colored K
  step : ∀ i, path.app _ (inclusion.app _ (generator i)) = Stairs.key c i

theorem resolution [SSet.Quasicategory K] (h : FiniteCones K) (q : Countable (Core K)) :
    Nonempty (Resolution K) := by
  letI := colored_quasi (K:=K)
  obtain ⟨T,s,c,n⟩ := exhaust h q
  obtain ⟨p,e⟩ := thread c
  exact ⟨⟨T,s,c,n,p,e⟩⟩

namespace Resolution
variable (R : Resolution K)

def ray : naturals ⟶ K := R.path ≫ forget K

variable [SSet.Quasicategory S] (d : K ⟶ S)

/-- Full coherent cocones, over exactly the original index. -/
theorem initial_iff (x : ConeData d 0) :
    IsColimitVertex d x ↔ IsColimitVertex (R.ray ≫ d)
      ((Cocones.restrict R.ray rfl).app _ x) := by
  let w := (Cocones.restrict (d:=d) (forget K) rfl).app _ x
  have h := Stairs.criterion R.c R.norm (forget K ≫ d) R.path R.step w
  exact ⟨fun i => h.mp (label_initial d x i),fun i => label_reflect d w (h.mpr i)⟩

theorem realize (v : ConeData (R.ray ≫ d) 0) (hv : IsColimitVertex _ v) :
    ∃ x : ConeData d 0, IsColimitVertex d x ∧ x.tip = v.tip := by
  let F := Stairs.series R.c R.norm (forget K ≫ d)
  have e : inclusion ≫ (R.ray ≫ d) = F.seq :=
    Stairs.spine_eq R.c R.norm (forget K ≫ d) R.path R.step
  obtain ⟨z,_,a,b⟩ := F.from_ordinal v hv e
  exact ⟨_,label_reflect d _ a,b⟩

theorem test {U : SSet.{u+1}} [SSet.Quasicategory U]
    (p : S ⟶ U) {v : ConeData (R.ray ≫ d) 0}
    (hv : IsColimitVertex _ v) {x : ConeData d 0} (hx : IsColimitVertex d x) :
    IsColimitVertex (d ≫ p) (Spaces.applyCone p x) ↔
      IsColimitVertex ((R.ray ≫ d) ≫ p) (Spaces.applyCone p v) := by
  have r := (R.initial_iff d x).mp hx
  constructor
  · intro h
    exact Capped.change p r hv ((R.initial_iff (d ≫ p) _).mp h)
  intro h
  exact (R.initial_iff (d ≫ p) _).mpr (Capped.change p hv r h)

end Resolution

open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open FieldStages.Weights.Telescope.Coherent (chosen universal)
variable {k : Type u} [Field k] (d : K ⟶ ambient k)

/-- Simultaneous existence and identification of the signed telescope apex. -/
theorem telescope (R : Resolution K) :
    ∃ x : ConeData d 0, IsColimitVertex d x ∧ x.tip = (chosen (R.ray ≫ d)).tip := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  exact R.realize d _ (universal _)

/-- Preservation for countably many nondegenerate cells. -/
theorem mapped [SSet.Quasicategory K] (h : FiniteCones K) (q : Countable (Core K))
    {A : Ch k} (good : PerfectNerve.Good A) {x : ConeData d 0} (hx : IsColimitVertex d x) :
    IsColimitVertex (d ≫ Spaces.toSpaces A) (Spaces.applyCone (Spaces.toSpaces A) x) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  letI := Spaces.quasicategory.{u}
  obtain ⟨R⟩ := resolution h q
  exact (R.test d _ (universal _) hx).mpr (Spaces.Bridge.sequential A _ good)

end GLCFoundations.Rungs
