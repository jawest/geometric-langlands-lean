import GLCFirstQuadrantCoordinates

/-! The total edge's first coherence is a genuine chain homotopy,
not merely a vanishing statement after cohomology. -/
open CategoryTheory
namespace GLCAmitsurTotalOverlapHomotopy
open GLCFirstQuadrantCoordinates
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
attribute [local instance] GLCAmitsurTotal.upNatSigns
local notation "up" => ComplexShape.up ℕ
variable {A : Type u} [CommRing A]
variable (K : HomologicalComplex₂ (ModuleCat.{u} A) up up)
local notation "T" => K.total up

/-- The column-one component, of degree minus one. -/
def overlapHom (i j : ℕ) : (T).X i ⟶ (K.X 1).X j :=
  if h : 1+j=i then project K 1 j i h else 0

@[simp] theorem overlapHom_read (j : ℕ) :
    overlapHom K (j+1) j = project K 1 j (j+1) (by omega) := by
  simp [overlapHom, Nat.add_comm]

/-- The edge followed by the horizontal differential is nullhomotopic.
The actual witness reads column one with the sign from totalization. -/
def edgeNullhomotopy : Homotopy (edge K ≫ K.d 0 1) 0 where
  hom := overlapHom K
  zero i j h := by
    change ¬ j+1=i at h
    simp [overlapHom, Nat.add_comm, h]
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.prevD_zero_cochainComplex, Homotopy.dNext_cochainComplex, overlapHom_read]
      simp only [add_zero, HomologicalComplex.comp_f, HomologicalComplex.zero_f]
      exact (differential_to_bottom K 0).symm
    | succ q =>
      rw [Homotopy.prevD_succ_cochainComplex, Homotopy.dNext_cochainComplex,
        overlapHom_read, overlapHom_read]
      simp only [add_zero, HomologicalComplex.comp_f, HomologicalComplex.zero_f]
      have h := differential_to_interior K 0 q (q+1) (by omega)
      simp only [Nat.zero_add, pow_one, Units.neg_smul, one_smul] at h
      change project K 0 (q+1) (q+1) (by omega) ≫ (K.d 0 1).f (q+1) = _
      rw [h]
      abel

/-- At the first nontrivial degree the overlap homotopy reads the
right summand itself, not the vertex coordinate. -/
theorem homotopy_on_overlap (q : ℕ) :
    K.ιTotal up 1 q (q+1) (Nat.add_comm 1 q) ≫ (edgeNullhomotopy K).hom (q+1) q = 𝟙 _ := by
  change K.ιTotal up 1 q (q+1) (Nat.add_comm 1 q) ≫ overlapHom K (q+1) q = _
  rw [overlapHom_read]
  exact ι_project K 1 q (q+1) (by omega)

theorem homotopy_on_vertex (q : ℕ) :
    K.ιTotal up 0 (q+1) (q+1) (Nat.zero_add _) ≫
      (edgeNullhomotopy K).hom (q+1) q = 0 := by
  change K.ιTotal up 0 (q+1) (q+1) (Nat.zero_add _) ≫ overlapHom K (q+1) q = _
  rw [overlapHom_read]
  exact ι_project_other K 0 (q+1) 1 q (q+1) (Nat.zero_add _) (Nat.add_comm 1 q) (by decide)

/-- The next signed face relation reads column two: a degree-two
coordinate witnesses the difference of the two degree-one routes.
This is a chain-level identity; it does not assert a coherent limit. -/
theorem columnTwo_relation (q : ℕ) :
    project K 1 (q+1) (q+2) (by omega) ≫ (K.d 1 2).f (q+1) =
      (T).d (q+2) (q+2+1) ≫ project K 2 (q+1) (q+2+1) (by omega) -
        project K 2 q (q+2) (by omega) ≫ (K.X 2).d q (q+1) := by
  have h := differential_to_interior K 1 q (q+2) (by omega)
  rw [h]
  have hs : (-1 : ℤˣ) ^ (1+1) = 1 := by decide
  rw [hs, one_smul, add_sub_cancel_right]

end
end GLCAmitsurTotalOverlapHomotopy
