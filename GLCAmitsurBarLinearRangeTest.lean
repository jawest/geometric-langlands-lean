import GLCAmitsurBarLinearRange
import GLCAmitsurGaussianDiskTest

/-! Test the general homotopy term against the two disks. Even allowing
arbitrary object and arrow corrections, omitting its pair component fails. -/
open CategoryTheory Simplicial
namespace GLCAmitsurBarLinearTest
open GLCAmitsurGaussian GLCAmitsurGaussianDisk GLCAmitsurCohomologyRows
  GLCAmitsurBarLinear GLCAmitsurBarCycles GLCAmitsurBarClass GLCAmitsurBarScalar
  GLCAmitsurBarRetract GLCAmitsurBarObstruction GLCAmitsurNaturalityTriple
  GLCAmitsurNaturalityTriple.Test
open SimplexCategory (δ)
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
attribute [local instance] cover_nontrivial cover_flat

local notation "α" => δ (n := 0) 0
local notation "β" => δ (n := 1) 0
local notation "γ" => δ (n := 2) 0
local notation "x" => family (sample 0)

/-- The degree −3 component is indispensable for any strict target. -/
theorem forced (f : disks ⟶ disks) (u : layer W W (-1))
    (h : differential W W (-1) u =
      scalarPack W W x (scalar _) - scalarPack W W (fromBase B f) (fromBase_mem B f)) :
    hTwo α β γ D D u.val.val.2.2 3 0 ≠ 0 ∧
      hTwo α β γ D D u.val.val.2.2 5 2 ≠ 0 := by
  let z : Tetrahedron (fromBase B f).binary α β γ :=
    ⟨0, fun _ _ _ => rfl, by intro q; simp [defect, fromBase, stationaryFamily, dThree]⟩
  have e := required.2 (move α β γ x (fromBase B f) u.val (congrArg Subtype.val h) z)
  change hTwo α β γ D D u.val.val.2.2 3 0 + 0 ≠ 0 ∧
    hTwo α β γ D D u.val.val.2.2 5 2 + 0 ≠ 0 at e
  simpa only [add_zero] using e

theorem omit_pair_fails (f : disks ⟶ disks) :
    differential W W (-1) (primitive coeff x) ≠
      scalarPack W W x (scalar _) - scalarPack W W (fromBase B f) (fromBase_mem B f) := by
  intro h
  have e := (forced f _ h).1
  change hTwo α β γ D D 0 3 0 ≠ 0 at e
  rw [map_zero] at e
  exact e rfl

/-- The actual linear contraction supplies both nonzero contributions. -/
theorem realized :
    ∃ t : Ternary W W x,
      let u := homotopyTerm coeff x t
      differential W W (-1) u = scalarPack W W x (scalar _) -
        scalarPack W W (fromBase B (baseMap coeff x)) (fromBase_mem B _) ∧
      hTwo α β γ D D u.val.val.2.2 3 0 ≠ 0 ∧
      hTwo α β γ D D u.val.val.2.2 5 2 ≠ 0 := by
  obtain ⟨t⟩ := required.1
  have h := boundary coeff x coeff_one t (scalar _)
  exact ⟨t, h, forced _ _ h⟩

theorem nonsplit (X Y : Complex ℚ) (z : (target B X Y).homology 0) :
    Extends (tensorActions B X) (tensorActions B Y) z ↔
      sectionQ B X Y (readLin coeff X Y z) = z :=
  projector coeff coeff_one z

theorem contrast :
    sectionQ B disks disks (readLin coeff disks disks (value (sample 0))) = value (sample 0) ∧
      sectionQ B disks disks (readLin coeff disks disks (value (sample 1))) ≠ value (sample 1) := by
  constructor
  · exact (nonsplit _ _ _).mp ((test 0).mpr rfl)
  · exact fun e => wrong ⟨_,e⟩

end
end GLCAmitsurBarLinearTest
