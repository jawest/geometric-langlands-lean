import GLCAmitsurStageComplex
import GLCAmitsurCofaceFlat

/-! Compare stage-module cohomology with the strict semilinear row
on actual cohomology of the underlying A-linear complexes. -/
open CategoryTheory
open scoped TensorProduct
namespace GLCAmitsurStageCohomology
open GLCAmitsurCohomologyRows GLCAmitsurCofaceAlgebra GLCAmitsurStageComplex
  GLCAmitsurAugmentation GLCFlatCofaceHomology GLCAmitsurFrontCartesian
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

theorem cycleClass_smul {R : Type u} [CommRing R] (K : Complex R) (q : ℕ)
    (a : R) (x : K.X q) (hx : K.d q (q+1) x = 0)
    (ha : K.d q (q+1) (a • x) = 0) :
    cycleClass K q (a • x) ha = a • cycleClass K q x hx := by
  have h : cycleRep K q (a • x) ha = a • cycleRep K q x hx := by
    apply (ModuleCat.mono_iff_injective (K.iCycles q)).mp inferInstance
    change K.iCycles q (cycleRep K q (a • x) ha) =
      (K.iCycles q).hom (a • cycleRep K q x hx)
    rw [map_smul, iCycles_cycleRep, iCycles_cycleRep]
  change (K.homologyπ q).hom (cycleRep K q (a • x) ha) =
    a • (K.homologyπ q).hom (cycleRep K q x hx)
  rw [h, map_smul]

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (D : Diagram A B)

/-- Base restriction and the identity of underlying complexes give
the actual cohomology comparison. -/
def stageH (p q : ℕ) :
    (forgetStage (A := A) (B := B) p).obj ((stageComplex D p).homology q) ≅
      (D.obj p).homology q :=
  (restrictHomologyCompare A (power A B (p+1)) (stageComplex D p) q).symm ≪≫
    (hFunctor A q).mapIso (restrictComplex D p)

theorem stageH_read (p q : ℕ) (x : (stageComplex D p).X q)
    (hx : (stageComplex D p).d q (q+1) x = 0)
    (hy : (D.obj p).d q (q+1) x = 0) :
    (stageH D p q).hom (cycleClass (stageComplex D p) q x hx) =
      cycleClass (D.obj p) q x hy := by
  let R := power A B (p+1)
  let K := stageComplex D p
  have hx' : (forgetStageComplex D p).d q (q+1) x = 0 := hx
  have h₀ := restrict_cycleClass A R K q x hx
  have h₁ := (restrictHomologyCompare A R K q).inv_hom_id
  have h₂ := congrArg (fun y => (restrictHomologyCompare A R K q).inv y) h₀
  change (restrictHomologyCompare A R K q).inv
    ((restrictHomologyCompare A R K q).hom (cycleClass (forgetStageComplex D p) q x hx')) =
      (restrictHomologyCompare A R K q).inv (cycleClass K q x hx) at h₂
  have hr : (restrictHomologyCompare A R K q).inv (cycleClass K q x hx) =
      cycleClass (forgetStageComplex D p) q x hx' := by
    rw [← h₂]
    exact (apply_comp_id (restrictHomologyCompare A R K q).hom_inv_id _)
  change HomologicalComplex.homologyMap (restrictComplex D p).hom q
    ((restrictHomologyCompare A R K q).inv (cycleClass K q x hx)) = _
  rw [hr]
  obtain ⟨hz,hh⟩ := cycleClass_map (forgetStageComplex D p) (D.obj p)
    (restrictComplex D p).hom q x hx'
  exact hh

/-- The original A-linear cohomology comparison respects the actual
stage scalar action, not just the restricted base action. -/
theorem stageH_action (p q : ℕ) (a : power A B (p+1)) (z : (stageComplex D p).homology q) :
    (stageH D p q).hom (a • z) =
      cohomologyAction D p q a ((stageH D p q).hom z) := by
  let K := stageComplex D p
  obtain ⟨x,hx,rfl⟩ := cycleClass_lift K q z
  have hxA : (D.obj p).d q (q+1) x = 0 := by
    rw [stageComplex_d] at hx
    exact hx
  have hax : K.d q (q+1) (a • x) = 0 := by
    change (K.d q (q+1)).hom (a • x) = 0
    rw [map_smul, hx, smul_zero]
  obtain ⟨haxA,hm⟩ := cycleClass_map (D.obj p) (D.obj p) (D.action p a) q x hxA
  rw [← cycleClass_smul K q a x hx hax, stageH_read D p q x hx hxA]
  change (stageH D p q).hom (cycleClass K q (a • x) hax) =
    HomologicalComplex.homologyMap (D.action p a) q (cycleClass (D.obj p) q x hxA)
  rw [hm]
  exact stageH_read D p q (a • x) hax haxA

/-- The cohomology comparison is an isomorphism over the stage
ring with its recovered scalar action. -/
def stageHLinear (p q : ℕ) :
    (stageComplex D p).homology q ≃ₗ[power A B (p+1)]
      stageObj (cohomologyRow D q) p := by
  letI := stageModule (cohomologyRow D q) p
  let e := stageH D p q
  exact
    { toFun := e.hom.hom
      invFun := e.inv.hom
      left_inv := fun x => apply_comp_id e.hom_inv_id x
      right_inv := fun x => apply_comp_id e.inv_hom_id x
      map_add' := map_add e.hom.hom
      map_smul' := stageH_action D p q }

/-- Reading the unit of the actual chain adjoint on a representative
gives the underlying strict diagram coface. -/
theorem stageAdjoint_unit (p : ℕ) (i : Fin (p+2)) (q : ℕ)
    (x : (stageComplex D p).X q) :
    letI : Algebra (power A B (p+1)) (power A B (p+2)) := (face A B (p+1) i).toAlgebra
    (stageAdjoint D p i).f q ((1 : power A B (p+2)) ⊗ₜ[power A B (p+1)] x) =
      (D.face p i).f q x := by
  letI : Algebra (power A B (p+1)) (power A B (p+2)) := (face A B (p+1) i).toAlgebra
  let e := ModuleCat.extendRestrictScalarsAdj (cofaceRing A B p i)
  let g := (stageAdjoint D p i).f q
  have h : e.homEquiv _ _ g = (stageFace D p i).f q :=
    Equiv.apply_symm_apply (e.homEquiv _ _) _
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x

/-- The actual cohomology-row coface, expressed with restricted scalars. -/
def rowArrow (p q : ℕ) (i : Fin (p+2)) :
    stageObj (cohomologyRow D q) p ⟶ (restrictCoface (A := A) (B := B) p i).obj
      (stageObj (cohomologyRow D q) (p+1)) := by
  let S := cohomologyRow D q
  letI := stageModule S p
  letI := stageModule S (p+1)
  letI : Module (power A B (p+1)) (S.obj (p+1)) :=
    Module.compHom _ (cofaceRing A B p i)
  let d : S.obj p →ₗ[power A B (p+1)] S.obj (p+1) :=
    { toFun := S.face p i
      map_add' := map_add (S.face p i)
      map_smul' := S.respects p i }
  change ModuleCat.of (power A B (p+1)) (S.obj p) ⟶
    ModuleCat.of (power A B (p+1)) (S.obj (p+1))
  exact ModuleCat.ofHom d

def rowAdjoint (p q : ℕ) (i : Fin (p+2)) :
    (extendCoface (A := A) (B := B) p i).obj (stageObj (cohomologyRow D q) p) ⟶
      stageObj (cohomologyRow D q) (p+1) :=
  ((ModuleCat.extendRestrictScalarsAdj (cofaceRing A B p i)).homEquiv _ _).symm
    (rowArrow D p q i)

/-- The square identifying the actual stage adjoint's induced cohomology
map with the cohomology-row adjoint. Checked on represented cycles. -/
theorem cohomologyAdjoint_square [Module.Flat A B] (p q : ℕ) (i : Fin (p+2)) :
    letI : Algebra (power A B (p+1)) (power A B (p+2)) := (face A B (p+1) i).toAlgebra
    letI := GLCAmitsurCofaceFlat.face_flat A B (p+1) i
    (extendCoface p i).map (stageHLinear D p q).toModuleIso.hom ≫ rowAdjoint D p q i =
      adjointHomology (power A B (p+1)) (power A B (p+2)) (stageComplex D p)
        (stageAdjoint D p i) q ≫ (stageHLinear D (p+1) q).toModuleIso.hom := by
  let P := power A B (p+1)
  let Q := power A B (p+2)
  letI : Algebra P Q := (face A B (p+1) i).toAlgebra
  letI : Module.Flat P Q := GLCAmitsurCofaceFlat.face_flat A B (p+1) i
  let adj := ModuleCat.extendRestrictScalarsAdj (cofaceRing A B p i)
  let e₀ := (stageHLinear D p q).toModuleIso
  let e₁ := (stageHLinear D (p+1) q).toModuleIso
  let h := adjointHomology P Q (stageComplex D p) (stageAdjoint D p i) q
  change (extendCoface p i).map e₀.hom ≫ rowAdjoint D p q i = h ≫ e₁.hom
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
  change e₀.hom ≫ (adj.homEquiv _ _) ((adj.homEquiv _ _).symm (rowArrow D p q i)) =
    (adj.homEquiv _ _) h ≫ (restrictCoface p i).map e₁.hom
  rw [Equiv.apply_symm_apply]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨x,hx,rfl⟩ := cycleClass_lift (stageComplex D p) q z
  have hxA : (D.obj p).d q (q+1) x = 0 := by
    rw [stageComplex_d] at hx
    exact hx
  obtain ⟨hy,hh⟩ := adjointHomology_unit_read P Q (stageComplex D p)
    (stageAdjoint D p i) q x hx
  obtain ⟨hyA,hhA⟩ := cycleClass_map (D.obj p) (D.obj (p+1)) (D.face p i) q x hxA
  change HomologicalComplex.homologyMap (D.face p i) q
      ((stageH D p q).hom (cycleClass (stageComplex D p) q x hx)) =
    (stageH D (p+1) q).hom ((adj.homEquiv _ _) h (cycleClass (stageComplex D p) q x hx))
  rw [stageH_read D p q x hx hxA, hhA]
  change _ = (stageH D (p+1) q).hom
    ((ModuleCat.extendRestrictScalarsAdj (algebraMap P Q)).homEquiv _ _ h
      (cycleClass (stageComplex D p) q x hx))
  rw [hh]
  let y := (stageAdjoint D p i).f q ((1 : Q) ⊗ₜ[P] x)
  have he : y = (D.face p i).f q x := stageAdjoint_unit D p i q x
  have hy' : (D.obj (p+1)).d q (q+1) y = 0 := by rw [he]; exact hyA
  calc
    _ = cycleClass (D.obj (p+1)) q y hy' := by congr 1; exact he.symm
    _ = _ := (stageH_read D (p+1) q y hy hy').symm

theorem rowAdjoint_isIso [Module.Flat A B] (p q : ℕ) (i : Fin (p+2))
    [QuasiIso (stageAdjoint D p i)] : IsIso (rowAdjoint D p q i) := by
  let P := power A B (p+1)
  let Q := power A B (p+2)
  letI : Algebra P Q := (face A B (p+1) i).toAlgebra
  letI : Module.Flat P Q := GLCAmitsurCofaceFlat.face_flat A B (p+1) i
  let e₀ := (extendCoface p i).mapIso (stageHLinear D p q).toModuleIso
  let e₁ := (stageHLinear D (p+1) q).toModuleIso
  let h := adjointHomology P Q (stageComplex D p) (stageAdjoint D p i) q
  letI : IsIso h := adjointHomology_isIso P Q (stageComplex D p) (stageAdjoint D p i) q
  have hs : e₀.hom ≫ rowAdjoint D p q i = h ≫ e₁.hom :=
    cohomologyAdjoint_square D p q i
  have he : rowAdjoint D p q i = e₀.inv ≫ (h ≫ e₁.hom) := by
    rw [← hs, Iso.inv_hom_id_assoc]
  rw [he]
  infer_instance

attribute [local instance] GLCAmitsurTotal.upNatSigns
open GLCAmitsurOppositeVertex

/-- The actual first-quadrant edge is an isomorphism under quasi-isomorphism
of the front chain adjoints and the opposite vertex chain adjoint. -/
theorem edge_of_cartesian_chain [Module.FaithfullyFlat A B]
    (front : ∀ p, QuasiIso (stageAdjoint D p 0))
    (opposite : QuasiIso (stageAdjoint D 0 1)) (q : ℕ) :
    IsIso (GLCFirstQuadrantCoordinates.edgeToKernel (bicomplex D) q) := by
  apply edge_of_cohomology
  · intro k p
    letI := front p
    exact rowAdjoint_isIso D p k 0
  · intro k
    letI := opposite
    exact rowAdjoint_isIso D 0 k 1

end
end GLCAmitsurStageCohomology
