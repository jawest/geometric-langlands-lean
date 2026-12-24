import GLCAmitsurBarPrismRange
import GLCAmitsurBarObstructionTest

/-! Signed controls over the two-sheeted rational cover. -/
open CategoryTheory Simplicial
namespace GLCAmitsurBarPrismTest
open GLCAmitsurCohomologyRows GLCAmitsurBarScalar GLCAmitsurBarRetract
  GLCAmitsurBarCycles GLCAmitsurBarCyclesTest GLCAmitsurBarScalarTest
  GLCAmitsurCanonicalTracks.Test GLCAmitsurNaturalityCell.Test
  GLCAmitsurNaturalityTriple.Test GLCAmitsurBarSectionTest
  GLCAmitsurCanonicalCosimplicial GLCAmitsurBarObstruction GLCAmitsurBarObstructionTest
  GLCAmitsurBarPrism
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  [Module.FaithfullyFlat A B] {X : Complex A}
local notation "U" => tensorActions B X

def IdentityClass (x : Family (A := A) (diagramOf B X) (diagramOf B X))
    (hx : coordinates x ∈ compatible U U) : Prop :=
  scalarClass U U x hx = send B (𝟙 X) ∧ scalarClass U U x hx ≠ 0

theorem identity_of_extension (e : B →ₐ[A] A) (h : ∀ m n, X.d m n = 0)
    (x : Family (A := A) (diagramOf B X) (diagramOf B X))
    (hx : coordinates x ∈ compatible U U)
    (hi : x.app ⦋0⦌ = 𝟙 _) (p : Survives U U x hx) (ne : Detect B (𝟙 X) 0) :
    IdentityClass x hx := by
  have eq := (projector e h h _).mp p
  have vi : x.app ⦋0⦌ = (cosimplicialMap (B := B) (𝟙 X)).app ⦋0⦌ := by
    change x.app ⦋0⦌ = ((cosimplicialFunctor (B := B)).map (𝟙 X)).app ⦋0⦌
    rw [CategoryTheory.Functor.map_id]
    exact hi
  rw [read_class, vi, read_map, section_mk] at eq
  refine ⟨eq.symm, ?_⟩
  rw [← eq]
  intro hz
  apply ne
  rw [hz, ← section_mk, map_zero, map_zero]

end

/-- The nonzero path and pair entries disappear in the quotient, while
the identity survives. -/
theorem unit_identity : IdentityClass (family unitFaces) (admissible unitFaces) :=
  identity_of_extension (AlgHom.fst ℚ ℚ ℚ) d_zero _ _ rfl unit_survives id_detected

open SimplexCategory (δ)
theorem signed_control :
    IdentityClass (family unitFaces) (admissible unitFaces) ∧
    ((family unitFaces).squares.path (δ (n := 0) 0)).hom 1 0 ≠ 0 ∧
    ((family unitFaces).binary.face (δ (n := 0) 0) (δ (n := 1) 0)).hom 2 0 ≠ 0 ∧
    Blocked R R (family unitFaces) (family flipped) (admissible unitFaces)
      (admissible flipped) (δ (n := 0) 0) (δ (n := 1) 0) (δ (n := 2) 0) :=
  ⟨unit_identity, arrow_nonzero _, pair_nonzero, signed_blocked⟩

end
end GLCAmitsurBarPrismTest
