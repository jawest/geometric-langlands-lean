import GLCAmitsurUnsplitDK
import GLCAmitsurEffaceTest
import GLCAmitsurShiftTest

/-! Over ℤ[1/2] × ℤ[1/3], map the reduction-mod-two loop from the
dg Hom of (ℤ --2→ ℤ) into ℤ/2 in degree zero. Its double bounds an
actual triangle, whereas one copy cannot bound with two zero sides. -/
open CategoryTheory MonoidalCategory HomologicalComplex ComplexShape Simplicial
open GLCAmitsurRoof GLCAmitsurDG GLCAmitsurEnriched GLCAmitsurLoop
open CategoryTheory.Abelian.DoldKan (N)
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 190000
namespace GLCAmitsurUnsplit

open GLCAmitsurEfface (cover integral_flat no_functional)
open GLCAmitsurRoofTest (twice line_projective)
open GLCAmitsurShiftTest (R slot slot_live slot_twice)
open GLCAmitsurShift (cycleIso readCycles slots)
open GLCFoundations

abbrev L := P twice

theorem lowerL : L.IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact isZero_double_X twice r01 i (by omega) (by omega)

theorem upperL : L.IsStrictlyLE 1 := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  exact isZero_double_X twice r01 i (by omega) (by omega)

theorem lowerR : R.IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact isZero_single_obj_X _ _ _ _ (by omega)

theorem projL (i : ℤ) : Projective (L.X i) := by
  by_cases h : i = 0
  · subst i; exact Projective.of_iso (e₀ twice).symm line_projective
  by_cases t : i = 1
  · subst i; exact Projective.of_iso (e₁ twice).symm line_projective
  exact (isZero_double_X twice r01 i h t).projective

attribute [local instance] lowerL lowerR upperL GLCAmitsurDG.read_iso
abbrev E : Objects ℤ := ⟨L,lowerL⟩
abbrev F : Objects ℤ := ⟨R,lowerR⟩
abbrev X := dg L R
abbrev W := GLCAmitsurLong.simplicialWord L R cover
abbrev ι : X ⟶ W := image cover E F

/-- Compute on the base dg complex without a functional on the cover. -/
def base_coordinates {A : Type u} [CommRing A] {U V : ModuleCat.{u} A} (a : U ⟶ V)
    (T : ZCh A) [(P a).IsStrictlyGE 0] [T.IsStrictlyGE 0] :
    ((N.obj (dg (P a) T)).homology 1) ≃ₗ[A] slots a T :=
  ((normal (linearHomComplex A (P a) T) 1 ≪≫
    (homologyFunctor (ModuleCat.{u} A) (up ℤ) (-1)).mapIso (asIso (GLCAmitsurDG.read (P a) T)) ≪≫
    cycleIso a T).toLinearEquiv).trans (readCycles a T)

abbrev coordinates := base_coordinates twice R

def generator := coordinates.symm slot

def loopEdge : basedEdges X := (edgeClass_surjective X generator).choose

theorem loop_coordinate : edgeClass X loopEdge = generator :=
  (edgeClass_surjective X generator).choose_spec

theorem loop_live : edgeClass X loopEdge ≠ 0 := by
  rw [loop_coordinate]
  exact (map_ne_zero_iff _ coordinates.symm.injective).mpr slot_live

theorem loop_order : edgeClass X loopEdge + edgeClass X loopEdge = 0 := by
  rw [loop_coordinate,generator,← map_add,slot_twice,map_zero]

def mapped : basedEdges W := mapBasedEdge X ι loopEdge

theorem endpoints : d W 0 mapped.val = 0 ∧ d W 1 mapped.val = 0 := mapped.property

section
attribute [local instance 2000] Algebra.toModule
theorem integral_based : GLCDKFree.based ι ∧ ¬ ∃ ε : cover →ₗ[ℤ] ℤ, ε 1 = 1 := by
  letI := integral_flat
  exact ⟨embedding_based cover E F 1 projL,no_functional⟩
end

theorem mapped_live : edgeClass W mapped ≠ 0 := by
  letI := integral_flat
  intro h
  apply loop_live
  apply (image_class cover E F 1 projL 1).injective
  rw [map_zero]
  exact (edgeClass_naturality X ι loopEdge).trans h

theorem mapped_order : edgeClass W mapped + edgeClass W mapped = 0 := by
  rw [mapped,← edgeClass_naturality,← map_add,loop_order,map_zero]

theorem fills_double :
    ∃ t : W _⦋2⦌, D W 2 t = mapped.val ∧ D W 0 t = mapped.val ∧ D W 1 t = 0 := by
  letI := integral_flat
  have h := (triangle cover E F 1 projL loopEdge 0 loopEdge).mpr (by
    rw [triangle_iff, ← turn_add,turn_eq,map_add,loop_order,map_zero])
  rw [map_zero] at h
  exact h

theorem fails_single :
    ¬ ∃ t : W _⦋2⦌, D W 2 t = 0 ∧ D W 0 t = mapped.val ∧ D W 1 t = 0 := by
  intro h
  have he := (triangle_iff W 0 mapped 0).mp h
  rw [← turn_add,zero_add,turn_eq,map_zero] at he
  exact mapped_live he

end GLCAmitsurUnsplit
