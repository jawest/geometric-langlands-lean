import GLCAmitsurBarSection
import GLCAmitsurBarScalarTest

/-! The split retraction detects base morphisms, but forgets a genuine
higher class on the faithfully flat rational cover. -/
open CategoryTheory Simplicial
namespace GLCAmitsurBarSectionTest
open GLCAmitsurCohomologyRows GLCAmitsurBarScalar GLCAmitsurBarRetract
  GLCAmitsurBarCycles GLCAmitsurBarCyclesTest GLCAmitsurBarScalarTest
  GLCAmitsurCanonicalTracks.Test GLCAmitsurNaturalityCell.Test
  GLCAmitsurNaturalityTriple.Test GLCAmitsurCanonicalTracks
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  [Module.FaithfullyFlat A B] {X Y : Complex A}
local notation "U" => tensorActions B X
local notation "V" => tensorActions B Y

/-- A nonzero class in the kernel cannot occur in the range of the strict section. -/
theorem off_section (e : B →ₐ[A] A) (x y : Family (diagramOf B X) (diagramOf B Y))
    (hx : coordinates x ∈ compatible U V) (hy : coordinates y ∈ compatible U V)
    (h : x.app = y.app) (n : Distinct U V x hx y hy) :
    let z := scalarClass U V x hx - scalarClass U V y hy
    z ≠ 0 ∧ read X Y e z = 0 ∧ z ∉ LinearMap.range (sectionQ B X Y) := by
  intro z
  have nz : z ≠ 0 := sub_ne_zero.mpr n
  have zero : read X Y e z = 0 := by
    dsimp only [z]
    rw [map_sub, read_class, read_class, h, sub_self]
  refine ⟨nz, zero, ?_⟩
  rintro ⟨w,hw⟩
  rw [← hw, retraction e w] at zero
  rw [zero, map_zero] at hw
  exact nz hw.symm

def Misses (e : B →ₐ[A] A) (x y : Family (diagramOf B X) (diagramOf B Y))
    (hx : coordinates x ∈ compatible U V) (hy : coordinates y ∈ compatible U V) : Prop :=
  let z := scalarClass U V x hx - scalarClass U V y hy
  z ≠ 0 ∧ read X Y e z = 0 ∧ z ∉ LinearMap.range (sectionQ B X Y)

/-- The two binary choices have identical object and arrow maps. Their
difference survives the restricted quotient and is invisible to evaluation. -/
theorem signed_kernel : Misses (AlgHom.fst ℚ ℚ ℚ) (family unitFaces) (family flipped)
    (admissible unitFaces) (admissible flipped) :=
  off_section _ _ _ _ _ same_lower.1 GLCAmitsurBarScalarTest.distinct

theorem id_not_null : ¬ Nonempty (Homotopy (𝟙 lines) 0) := by
  rintro ⟨h⟩
  have z := h.comm 0
  dsimp [dNext,prevD] at z
  simp only [d_zero, Limits.comp_zero, Limits.zero_comp, zero_add, add_zero] at z
  have eq := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom z) (1:ℚ)
  exact (one_ne_zero : (1:ℚ) ≠ 0) eq

def Detect (B : Type) [CommRing B] [Algebra A B] (f g : X ⟶ Y) : Prop :=
  send B f ≠ send B g

theorem detects (e : B →ₐ[A] A) (f g : X ⟶ Y) (h : ¬ Nonempty (Homotopy f g)) :
    Detect B f g := by
  intro eq
  obtain ⟨t⟩ := (strict_iff e f g).mp eq
  exact h ⟨descend t⟩

theorem id_detected : Detect Cover (𝟙 lines) 0 :=
  detects (AlgHom.fst ℚ ℚ ℚ) _ _ id_not_null

end
end GLCAmitsurBarSectionTest
