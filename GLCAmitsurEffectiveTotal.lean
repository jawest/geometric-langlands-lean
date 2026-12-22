import GLCAmitsurStageCohomology

/-! The kernel of the total edge is the ordinary fixed part. -/
open CategoryTheory CategoryTheory.Limits
open scoped BigOperators TensorProduct
namespace GLCAmitsurEffectiveTotal
open GLCAmitsurCohomologyRows GLCAmitsurCofaceAlgebra GLCAmitsurFixedPropagation
  GLCAmitsurFrontCartesian GLCAmitsurOppositeVertex GLCAmitsurStageComplex
  GLCAmitsurStageCohomology GLCFirstQuadrantCoordinates GLCAmitsurNormalizedCoassoc
  GLCAmitsurAugmentation GLCFlatCofaceHomology
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (D : Diagram A B)
abbrev total := (bicomplex D).total (ComplexShape.up ℕ)

abbrev firstMap (q : ℕ) := HomologicalComplex.homologyMap ((bicomplex D).d 0 1) q

theorem firstMap_read (q : ℕ) : (firstMap D q).hom =
    (cohomologyRow D q).face 0 0 - (cohomologyRow D q).face 0 1 := by
  change ((hFunctor A q).map ((bicomplex D).d 0 (0+1))).hom = _
  rw [show (bicomplex D).d 0 (0+1) = differential D 0 from CochainComplex.of_d _ _ _ _,
    differential_cohomology]
  change (∑ i : Fin 2, (-1 : A)^i.val • (cohomologyRow D q).face 0 i) = _
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
    sub_eq_add_neg]

/-- Compare the actual kernel in ModuleCat with the fixed submodule. -/
def kernelFixed (q : ℕ) :
    kernel (firstMap D q) ≅ ModuleCat.of A (cohomologyRow D q).toFaces.fixed :=
  ModuleCat.kernelIsoKer (firstMap D q) ≪≫
    (LinearEquiv.ofEq _ _ (congrArg LinearMap.ker (firstMap_read D q))).toModuleIso

theorem kernelFixed_read (q : ℕ) :
    (kernelFixed D q).hom ≫ ModuleCat.ofHom (cohomologyRow D q).toFaces.fixed.subtype =
      kernel.ι (firstMap D q) := by
  rw [← ModuleCat.kernelIsoKer_hom_ker_subtype]
  rfl

/-- The actual edge map factored through degree-zero fixed classes. -/
def edgeFixed (q : ℕ) :
    (total D).homology q ⟶ ModuleCat.of A (cohomologyRow D q).toFaces.fixed :=
  edgeToKernel (bicomplex D) q ≫ (kernelFixed D q).hom

theorem edgeFixed_read (q : ℕ) :
    edgeFixed D q ≫ ModuleCat.ofHom (cohomologyRow D q).toFaces.fixed.subtype =
      HomologicalComplex.homologyMap (edge (bicomplex D)) q := by
  rw [edgeFixed, Category.assoc, kernelFixed_read, edgeToKernel_read]

theorem edgeFixed_isIso [Module.FaithfullyFlat A B]
    (front : ∀ p, QuasiIso (stageAdjoint D p 0))
    (opposite : QuasiIso (stageAdjoint D 0 1)) (q : ℕ) :
    IsIso (edgeFixed D q) := by
  letI := edge_of_cartesian_chain D front opposite q
  unfold edgeFixed
  infer_instance

/-- The edge seen as a map to the restriction of the original
stage-zero complex. -/
def totalEdge : total D ⟶ forgetStageComplex D 0 :=
  edge (bicomplex D) ≫ (restrictComplex D 0).inv

/-- The actual scalar-extension adjoint of the total edge. -/
def totalCounit :
    ((ModuleCat.extendScalars (algebraMap A (power A B 1))).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (total D) ⟶ stageComplex D 0 where
  f q := ((ModuleCat.extendRestrictScalarsAdj (algebraMap A (power A B 1))).homEquiv _ _).symm
    ((totalEdge D).f q)
  comm' q r h := by
    let e := ModuleCat.extendRestrictScalarsAdj (algebraMap A (power A B 1))
    change (e.homEquiv _ _).symm ((totalEdge D).f q) ≫ (stageComplex D 0).d q r =
      (ModuleCat.extendScalars (algebraMap A (power A B 1))).map ((total D).d q r) ≫
        (e.homEquiv _ _).symm ((totalEdge D).f r)
    rw [← e.homEquiv_naturality_right_symm, ← e.homEquiv_naturality_left_symm]
    apply congrArg (e.homEquiv _ _).symm
    exact (totalEdge D).comm q r

theorem totalCounit_unit (q : ℕ) (x : (total D).X q) :
    (totalCounit D).f q ((1 : power A B 1) ⊗ₜ[A] x) = (edge (bicomplex D)).f q x := by
  let e := ModuleCat.extendRestrictScalarsAdj (algebraMap A (power A B 1))
  have h : (e.homEquiv _ _) ((totalCounit D).f q) = (totalEdge D).f q :=
    Equiv.apply_symm_apply (e.homEquiv _ _) _
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x

abbrev fixedObj (q : ℕ) := ModuleCat.of A (cohomologyRow D q).toFaces.fixed

/-- The inclusion of fixed classes into the restricted cohomology vertex. -/
def vertexInclusion (q : ℕ) :
    fixedObj D q ⟶ (ModuleCat.restrictScalars (algebraMap A (power A B 1))).obj
      (stageObj (cohomologyRow D q) 0) := by
  let S := cohomologyRow D q
  let M := (ModuleCat.restrictScalars (algebraMap A (power A B 1))).obj (stageObj S 0)
  let f : fixedObj D q →ₗ[A] M :=
    { toFun := fun x => x.val
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => by
        change (algebraMap A (Module.End A ((D.obj 0).homology q)) a) x.val =
          S.action 0 (algebraMap A (power A B 1) a) x.val
        exact DFunLike.congr_fun ((S.action 0).commutes a).symm x.val }
  exact ModuleCat.ofHom (R := A) (X := fixedObj D q) (Y := M) f

/-- The scalar-extension adjoint of the fixed-part inclusion. -/
def vertexAdjoint (q : ℕ) :
    (ModuleCat.extendScalars (algebraMap A (power A B 1))).obj (fixedObj D q) ⟶
      stageObj (cohomologyRow D q) 0 :=
  ((ModuleCat.extendRestrictScalarsAdj (algebraMap A (power A B 1))).homEquiv _ _).symm
    (vertexInclusion D q)

theorem vertexAdjoint_isIso [Module.Flat A B] (q : ℕ)
    (front : ∀ p, QuasiIso (stageAdjoint D p 0))
    (opposite : QuasiIso (stageAdjoint D 0 1)) :
    IsIso (vertexAdjoint D q) := by
  let S := cohomologyRow D q
  have hs (p : ℕ) : Function.Bijective (S.frontStep p) := by
    letI := front p
    letI : IsIso (frontAdjoint S p) := rowAdjoint_isIso D p q 0
    exact frontStep_bijective S p
  letI := opposite
  letI : IsIso (oppositeAdjoint S) := rowAdjoint_isIso D 0 q 1
  let e := GLCFaithfullyFlatComplex.compareAt A (power A B 1) (fixedObj D q)
  have h (z : power A B 1 ⊗[A] S.toFaces.fixed) :
      vertexAdjoint D q (e z) = S.compare 0 z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul p x => rfl
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hc := vertexCompare_bijective S (hs 0) (hs 1)
  constructor
  · intro x y hxy
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    rw [h, h] at hxy
    rw [hc.1 hxy]
  · intro y
    obtain ⟨x,hx⟩ := hc.2 y
    exact ⟨e x, (h x).trans hx⟩

/-- On cohomology the total counit is extension of the edge-to-fixed
comparison followed by ordinary vertex recovery. -/
theorem totalCounit_square [Module.Flat A (power A B 1)] (q : ℕ) :
    adjointHomology A (power A B 1) (total D) (totalCounit D) q ≫
      (stageHLinear D 0 q).toModuleIso.hom =
    (ModuleCat.extendScalars (algebraMap A (power A B 1))).map (edgeFixed D q) ≫
      vertexAdjoint D q := by
  let P := power A B 1
  let e := ModuleCat.extendRestrictScalarsAdj (algebraMap A P)
  let g := adjointHomology A P (total D) (totalCounit D) q
  let h := (stageHLinear D 0 q).toModuleIso.hom
  change g ≫ h = (ModuleCat.extendScalars (algebraMap A P)).map (edgeFixed D q) ≫ vertexAdjoint D q
  apply (e.homEquiv _ _).injective
  rw [e.homEquiv_naturality_right, e.homEquiv_naturality_left]
  change (e.homEquiv _ _) g ≫ (ModuleCat.restrictScalars (algebraMap A P)).map h =
    edgeFixed D q ≫ (e.homEquiv _ _) ((e.homEquiv _ _).symm (vertexInclusion D q))
  rw [Equiv.apply_symm_apply]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨x,hx,rfl⟩ := cycleClass_lift (total D) q z
  obtain ⟨hy,hg⟩ := adjointHomology_unit_read A P (total D) (totalCounit D) q x hx
  obtain ⟨hyA,hA⟩ := cycleClass_map (total D) (D.obj 0) (edge (bicomplex D)) q x hx
  change (stageH D 0 q).hom ((e.homEquiv _ _) g (cycleClass (total D) q x hx)) =
    ((edgeFixed D q ≫ ModuleCat.ofHom (cohomologyRow D q).toFaces.fixed.subtype)
      (cycleClass (total D) q x hx))
  rw [hg, edgeFixed_read]
  change _ = (HomologicalComplex.homologyMap (edge (bicomplex D)) q)
    (cycleClass (total D) q x hx)
  let y := (totalCounit D).f q ((1 : P) ⊗ₜ[A] x)
  have he : y = (edge (bicomplex D)).f q x := totalCounit_unit D q x
  have hy' : (D.obj 0).d q (q+1) y = 0 := by rw [he]; exact hyA
  calc
    _ = cycleClass (D.obj 0) q y hy' := stageH_read D 0 q y hy hy'
    _ = cycleClass (D.obj 0) q ((edge (bicomplex D)).f q x) hyA := by congr 1
    _ = _ := hA.symm

/-- Strict nonnegative cartesian descent: the edge's actual
scalar-extension adjoint is a quasi-isomorphism. -/
theorem totalCounit_quasiIso [Module.FaithfullyFlat A B]
    (front : ∀ p, QuasiIso (stageAdjoint D p 0))
    (opposite : QuasiIso (stageAdjoint D 0 1)) : QuasiIso (totalCounit D) := by
  let P := power A B 1
  letI : Module.Flat A P := Module.Flat.of_linearEquiv (vertexRing A B).symm.toLinearEquiv
  rw [quasiIso_iff]
  intro q
  letI := edgeFixed_isIso D front opposite q
  letI := vertexAdjoint_isIso D q front opposite
  let e := (stageHLinear D 0 q).toModuleIso
  have h := totalCounit_square D q
  have hg : adjointHomology A P (total D) (totalCounit D) q =
      ((ModuleCat.extendScalars (algebraMap A P)).map (edgeFixed D q) ≫ vertexAdjoint D q) ≫ e.inv := by
    rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  haveI : IsIso (adjointHomology A P (total D) (totalCounit D) q) := by
    rw [hg]
    infer_instance
  have he : HomologicalComplex.homologyMap (totalCounit D) q =
      (homologyCompare A P (total D) q).hom ≫
        adjointHomology A P (total D) (totalCounit D) q := by
    unfold adjointHomology
    rw [Iso.hom_inv_id_assoc]
  rw [quasiIsoAt_iff_isIso_homologyMap, he]
  infer_instance

end
end GLCAmitsurEffectiveTotal
