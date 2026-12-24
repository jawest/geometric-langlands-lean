import GLCAmitsurBarObstructionLift
import GLCAmitsurBarSectionTest

/-! Evaluate the actual difference outside the strict summand. -/
open CategoryTheory Simplicial
namespace GLCAmitsurBarObstructionTest
open GLCAmitsurCohomologyRows GLCAmitsurBarScalar GLCAmitsurBarObstruction
  GLCAmitsurBarCycles GLCAmitsurBarCyclesTest GLCAmitsurBarScalarTest
  GLCAmitsurCanonicalTracks.Test GLCAmitsurNaturalityCell.Test
  GLCAmitsurNaturalityTriple GLCAmitsurNaturalityTriple.Test
  GLCAmitsurBarSectionTest
open SimplexCategory (δ)
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 140000

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable {P Q : SimplexCategory ⥤ Complex A} (U : Actions B P) (V : Actions B Q)
variable {i j k l : SimplexCategory} (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l)
variable (x y : Family P Q) (hx : coordinates x ∈ compatible U V)
  (hy : coordinates y ∈ compatible U V)

/-- For vanishing differentials in the two slots hit by the degree −3
boundary, one nonzero defect entry already obstructs every representative. -/
theorem detect_difference (dp : (P.obj i).d 2 3 = 0) (dq : (Q.obj l).d 0 0 = 0)
    (h : defect x.binary a b c 2 0 - defect y.binary a b c 2 0 ≠ 0) :
    obstruction U V a b c (scalarClass U V x hx - scalarClass U V y hy) ≠ 0 := by
  rw [map_sub, on_class, on_class, ← map_sub]
  intro eq
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ] at eq
  obtain ⟨r,_,e⟩ := eq
  have he := congrFun e 0
  change dThree r 2 0 = defect x.binary a b c 2 0 - defect y.binary a b c 2 0 at he
  apply h
  rw [← he]
  change r 2 0 ≫ (Q.obj l).d 0 0 + (P.obj i).d 2 3 ≫ r 3 0 = 0
  rw [dp,dq,Limits.zero_comp,Limits.comp_zero,add_zero]

def Blocked (hx : coordinates x ∈ compatible U V) (hy : coordinates y ∈ compatible U V)
    (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l) : Prop :=
  let z := scalarClass U V x hx - scalarClass U V y hy
  obstruction U V a b c z ≠ 0 ∧ ¬ Extends U V z

theorem blocked_of_detect (h : obstruction U V a b c
    (scalarClass U V x hx - scalarClass U V y hy) ≠ 0) :
    Blocked U V x y hx hy a b c :=
  ⟨h, fun e => h ((extends_iff U V _).mp e a b c)⟩

def Survives (hx : coordinates x ∈ compatible U V) : Prop :=
  Extends U V (scalarClass U V x hx)

theorem survives_zero
    (h : ∀ {i j k l : SimplexCategory} (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l),
      ∀ q, defect x.binary a b c (q+2) q = 0) : Survives U V x hx := by
  apply (extends_iff U V _).mpr
  intro i j k l a b c
  apply (zero_iff U V a b c x hx).mpr
  refine ⟨⟨0, fun _ _ _ => rfl, ?_⟩, Submodule.zero_mem _⟩
  intro q
  rw [h]
  simp [dThree]

end

local notation "α" => δ (n := 0) 0
local notation "β" => δ (n := 1) 0
local notation "γ" => δ (n := 2) 0

theorem signed_value :
    defect (choices unitFaces) α β γ 2 0 - defect (choices flipped) α β γ 2 0 =
    (-2 : ℚ) • (D.map (α ≫ β ≫ γ)).f 2 := by
  rw [defect_read unitFaces α β γ 0, defect_read flipped α β γ 0, ← sub_smul]
  have h : alternating unitFaces 0 1 2 3 - alternating flipped 0 1 2 3 = -2 := by
    norm_num [alternating, flipped, unitFaces, coboundary]
  exact congrArg (fun r : ℚ => r • (D.map (α ≫ β ≫ γ)).f 2) h

theorem signed_nonzero :
    defect (choices unitFaces) α β γ 2 0 - defect (choices flipped) α β γ 2 0 ≠ 0 := by
  rw [signed_value]
  have e : (D.map (α ≫ β ≫ γ)).f 2 ≠ 0 := operator_nonzero _
  exact smul_ne_zero (by norm_num : (-2 : ℚ) ≠ 0) e

/-- Same classes and order of subtraction as the previous signed_kernel. -/
theorem signed_blocked :
    Blocked R R (family unitFaces) (family flipped) (admissible unitFaces)
      (admissible flipped) α β γ :=
  blocked_of_detect R R α β γ _ _ _ _
    (detect_difference R R α β γ _ _ _ _ (stage_zero _ _ _) (stage_zero _ _ _) signed_nonzero)

theorem comparison :
    Misses (AlgHom.fst ℚ ℚ ℚ) (family unitFaces) (family flipped)
      (admissible unitFaces) (admissible flipped) ∧
    Blocked R R (family unitFaces) (family flipped) (admissible unitFaces)
      (admissible flipped) α β γ :=
  ⟨signed_kernel, signed_blocked⟩

/-- Positive control on all triples, including codegeneracies. -/
theorem unit_survives : Survives R R (family unitFaces) (admissible unitFaces) := by
  apply survives_zero
  intro i j k l a b c q
  change defect (choices unitFaces) a b c (q+2) q = 0
  rw [defect_read]
  have h : alternating unitFaces i.len j.len k.len l.len = 0 := by
    dsimp [alternating, unitFaces, coboundary]
    abel
  rw [h, zero_smul]

end
end GLCAmitsurBarObstructionTest
