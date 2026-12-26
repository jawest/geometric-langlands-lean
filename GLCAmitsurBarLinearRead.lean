import GLCAmitsurBarSection

/-! Strict restriction is split injective modulo homotopy for a linear
splitting of the unit. This part allows arbitrary internal differentials. -/
open CategoryTheory Simplicial TensorProduct
open scoped TensorProduct
namespace GLCAmitsurBarLinear
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurBarCycles
  GLCAmitsurBarScalar GLCAmitsurBarRetract GLCAmitsurCofaceAlgebra
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (ε : B →ₗ[A] A) (X Y : Complex A)
local notation "U" => tensorActions B X
local notation "V" => tensorActions B Y

/-- Evaluate the B factor of the vertex, retaining the final base factor. -/
def evalLin : power A B 1 →ₗ[A] A :=
  (TensorProduct.lid A A).toLinearMap.comp (ε.rTensor A)

def leaveLin : (diagramOf B Y).obj ⦋0⦌ ⟶ Y where
  f i := ModuleCat.ofHom ((TensorProduct.lid A (Y.X i)).toLinearMap.comp
    ((evalLin ε).rTensor (Y.X i)))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro b y
    change Y.d i j (evalLin ε b • y) = evalLin ε b • Y.d i j y
    rw [map_smul]

def restrictVertex : Z U V →ₗ[A] (X ⟶ Y) where
  toFun z := enter B X ≫ vertex U V ⦋0⦌ z ≫ leaveLin ε Y
  map_add' z w := by rw [map_add, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' a z := by rw [map_smul, Linear.smul_comp, Linear.comp_smul, RingHom.id_apply]

theorem restrict_boundary : LinearMap.range (segment (target B X Y)).moduleCatToCycles ≤
    LinearMap.ker ((nulls X Y).mkQ.comp (restrictVertex ε X Y)) := by
  rintro _ ⟨u,rfl⟩
  rw [LinearMap.mem_ker, LinearMap.comp_apply, ← (nulls X Y).mkQ.map_zero, base_eq]
  have h := ((atBoundary U V ⦋0⦌ u).compRight (leaveLin ε Y)).compLeft (enter B X)
  rw [Limits.zero_comp, Limits.comp_zero] at h
  exact ⟨h⟩

def readLin : (target B X Y).homology 0 →ₗ[A] Base X Y :=
  ((LinearMap.range (segment (target B X Y)).moduleCatToCycles).liftQ
    ((nulls X Y).mkQ.comp (restrictVertex ε X Y)) (restrict_boundary ε X Y)).comp
      (hIso (target B X Y)).hom.hom

variable {X Y} (hε : ε 1 = 1)
include hε

theorem read_strict (f : X ⟶ Y) :
    readLin ε X Y (send B f) = (nulls X Y).mkQ f := by
  have h : vertex U V ⦋0⦌ (scalarCycle U V (fromBase B f) (fromBase_mem B f)) =
      (fromBase B f).app ⦋0⦌ := by
    apply HomologicalComplex.hom_ext
    intro q
    exact diagonal_apply _ q
  unfold readLin send scalarClass
  rw [LinearMap.comp_apply]
  let i := hIso (target B X Y)
  have hi (v : (segment (target B X Y)).moduleCatHomology) : i.hom.hom (i.inv v) = v :=
    GLCAmitsurAugmentation.apply_comp_eq i.inv_hom_id v
  rw [hi]
  change (nulls X Y).mkQ (enter B X ≫ vertex U V ⦋0⦌
    (scalarCycle U V (fromBase B f) (fromBase_mem B f)) ≫ leaveLin ε Y) = _
  rw [h]
  apply congrArg (nulls X Y).mkQ
  apply HomologicalComplex.hom_ext
  intro m
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (ε 1 • (1 : A)) • f.f m x = f.f m x
  rw [hε, one_smul, one_smul]

theorem left_inverse [Module.FaithfullyFlat A B] :
    Function.LeftInverse (readLin ε X Y) (sectionQ B X Y) := by
  intro z
  obtain ⟨f,rfl⟩ := (nulls X Y).mkQ_surjective z
  exact read_strict ε hε f

theorem send_iff [Module.FaithfullyFlat A B] (f g : X ⟶ Y) :
    send B f = send B g ↔ Nonempty (Homotopy f g) := by
  rw [← section_mk, ← section_mk,
    (left_inverse (X := X) (Y := Y) ε hε).injective.eq_iff, base_eq]

end
end GLCAmitsurBarLinear
