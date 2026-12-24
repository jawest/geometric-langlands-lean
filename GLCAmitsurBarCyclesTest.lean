import GLCAmitsurBarClass
import GLCAmitsurNaturalityTripleTest

/-! Same object maps, same nonzero paths, different H⁰ classes of the first
three columns, detected by the obstruction on the next indexing simplex. -/
open CategoryTheory Simplicial
namespace GLCAmitsurBarCyclesTest
open GLCAmitsurBarTwo GLCAmitsurBarCycles GLCAmitsurBarClass
  GLCAmitsurNaturalityCell.Test GLCAmitsurNaturalityTriple.Test
open SimplexCategory (δ)
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

def family (w : Coefficient) : Family D D where
  app i := 𝟙 (D.obj i)
  squares := weighted lengths
  binary := choices w
  left := by
    intro i j a
    funext m n
    simp [choices, w.left]
  right := by
    intro i j a
    funext m n
    simp [choices, w.right]

/-- The comparison uses all total boundaries, including the object maps. -/
def Separate {A : Type} [CommRing A] {D E : SimplexCategory ⥤ GLCAmitsurCohomologyRows.Complex A}
    (x y : Family D E) : Prop := classOf x ≠ classOf y

theorem distinguish {A : Type} [CommRing A]
    {D E : SimplexCategory ⥤ GLCAmitsurCohomologyRows.Complex A}
    (x y : Family D E)
    (p : Nonempty (GLCAmitsurNaturalityTriple.Tetrahedron x.binary
      (δ (n := 0) 0) (δ (n := 1) 0) (δ (n := 2) 0)))
    (q : ¬ Nonempty (GLCAmitsurNaturalityTriple.Tetrahedron y.binary
      (δ (n := 0) 0) (δ (n := 1) 0) (δ (n := 2) 0))) :
    Separate x y :=
  fun h => q ((fill_iff (δ (n := 0) 0) (δ (n := 1) 0) (δ (n := 2) 0) x y h).mp p)

theorem arrow_nonzero (w : Coefficient) :
    ((family w).squares.path (δ (n := 0) 0)).hom 1 0 ≠ 0 := lengths_nonzero

theorem pair_nonzero :
    ((family unitFaces).binary.face (δ (n := 0) 0) (δ (n := 1) 0)).hom 2 0 ≠ 0 :=
  nonzero_face

theorem same_lower :
    (family unitFaces).app = (family flipped).app ∧
    (family unitFaces).squares = (family flipped).squares := ⟨rfl,rfl⟩

theorem distinct_classes : Separate (family unitFaces) (family flipped) :=
  distinguish _ _ fills obstructed

end
end GLCAmitsurBarCyclesTest
