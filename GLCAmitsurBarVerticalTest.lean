import GLCAmitsurBarVerticalRange
import GLCAmitsurBarObstructionTest

/-! The odd sign on a composite with the actual tensor actions over the
split rational cover. Both differential contributions are nonzero. -/
open CategoryTheory Simplicial
namespace GLCAmitsurBarVerticalTest
open GLCAmitsurCohomologyRows GLCAmitsurBarScalar GLCAmitsurBarRetract
  GLCAmitsurNaturalityCell.Test GLCAmitsurNaturalityTriple.Test
  GLCAmitsurBarObstruction GLCAmitsurNaturalityTriple GLCAmitsurBarTwo
  GLCAmitsurBarPrism GLCAmitsurCanonicalDiagram
open SimplexCategory (δ)
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000

abbrev J := diagramOf Cover disks
abbrev W := tensorActions Cover disks
def word := δ (n := 0) 0 ≫ δ (n := 1) 0 ≫ δ (n := 2) 0

/-- A single degree −3 entry semilinear along the entire composite. -/
def moving : Entries (J.obj ⦋0⦌) (J.obj ⦋3⦌) :=
  fun m n => if m = 3 ∧ n = 0 then (J.map word).f 0 else 0

theorem allowed : moving ∈ thirds W W word := by
  constructor
  · rw [along_iff]
    intro r m n
    by_cases h : m = 3 ∧ n = 0
    · obtain ⟨rfl,rfl⟩ := h
      change (W.act ⦋0⦌ r).f 0 ≫ (J.map word).f 0 =
        (J.map word).f 0 ≫ (W.act ⦋3⦌ (changeOf ℚ Cover word r)).f 0
      exact congrArg (fun y => y.f 0) (W.natural word r)
    · simp [moving,h]
  · intro m n h
    exact if_neg (by omega)

theorem disk_d (i : SimplexCategory) (m : ℕ) (h : m = 0 ∨ m = 2) :
    (J.obj i).d m (m+1) = 𝟙 ((J.obj i).X m) := by
  let L := tensorFunctor (scalarObj (A := ℚ) (B := Cover) i.len)
  have p : disks.d m (m+1) = 𝟙 (disks.X m) := by
    unfold disks
    rw [CochainComplex.of_d]
    exact if_pos h
  change L.map (disks.d m (m+1)) = 𝟙 (L.obj (disks.X m))
  rw [p, CategoryTheory.Functor.map_id]

theorem signed_read :
    vertical true moving 2 0 = (J.map word).f 0 ∧
    vertical true moving 3 1 = (J.map word).f 0 ∧
    vertical false moving 2 0 = -(J.map word).f 0 := by
  have h := disk_d ⦋0⦌ 2 (Or.inr rfl)
  have k := disk_d ⦋3⦌ 0 (Or.inl rfl)
  change (J.obj ⦋0⦌).d 2 3 = _ at h
  change (J.obj ⦋3⦌).d 0 1 = _ at k
  simp [vertical,moving,h,k]

theorem signed_nonzero :
    vertical true moving 2 0 ≠ 0 ∧ vertical true moving 3 1 ≠ 0 := by
  rw [signed_read.1,signed_read.2.1]
  exact ⟨operator_nonzero word,operator_nonzero word⟩

theorem disk_image (z : (target Cover disks disks).homology 0) :
    Extends W W z ↔ z ∈ LinearMap.range (sectionQ Cover disks disks) :=
  GLCAmitsurBarVertical.image_iff (AlgHom.fst ℚ ℚ ℚ) z

end
end GLCAmitsurBarVerticalTest
