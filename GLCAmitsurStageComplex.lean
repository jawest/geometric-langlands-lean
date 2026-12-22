import GLCAmitsurCohomologyRows
import GLCFlatCofaceHomology

/-! Recover the actual stage complexes from the chain endomorphism actions. -/
open CategoryTheory
namespace GLCAmitsurStageComplex
open GLCAmitsurCofaceAlgebra GLCAmitsurCohomologyRows
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (D : Diagram A B)

/-- Evaluation of the actual chain action at one vertical degree. -/
def actionAt (p q : ℕ) :
    power A B (p+1) →ₐ[A] Module.End A ((D.obj p).X q) where
  toFun r := ((D.action p r).f q).hom
  map_zero' := by rw [map_zero]; rfl
  map_one' := by rw [map_one]; rfl
  map_add' r s := by rw [map_add]; rfl
  map_mul' r s := by rw [map_mul]; rfl
  commutes' a := by
    rw [(D.action p).commutes]
    rfl

def stageModuleAt (p q : ℕ) : Module (power A B (p+1)) ((D.obj p).X q) :=
  Module.compHom _ (actionAt D p q).toRingHom

theorem stageTowerAt (p q : ℕ) :
    letI := stageModuleAt D p q
    IsScalarTower A (power A B (p+1)) ((D.obj p).X q) := by
  letI := stageModuleAt D p q
  refine ⟨fun a r x => ?_⟩
  change actionAt D p q (a • r) x = a • actionAt D p q r x
  rw [map_smul, LinearMap.smul_apply]

def stageObjAt (p q : ℕ) : ModuleCat.{u} (power A B (p+1)) := by
  letI := stageModuleAt D p q
  exact ModuleCat.of _ ((D.obj p).X q)

def stageDiff (p q r : ℕ) : stageObjAt D p q ⟶ stageObjAt D p r := by
  letI := stageModuleAt D p q
  letI := stageModuleAt D p r
  let f : ((D.obj p).X q) →ₗ[power A B (p+1)] ((D.obj p).X r) :=
    { toFun := ((D.obj p).d q r).hom
      map_add' := map_add ((D.obj p).d q r).hom
      map_smul' := fun a x => by
        change (D.obj p).d q r ((D.action p a).f q x) =
          (D.action p a).f r ((D.obj p).d q r x)
        exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((D.action p a).comm q r)) x }
  exact ModuleCat.ofHom f

theorem stageDiff_apply (p q r : ℕ) (x : (D.obj p).X q) :
    stageDiff D p q r x = (D.obj p).d q r x := rfl

/-- The actual cochain complex over the stage algebra. -/
def stageComplex (p : ℕ) : CochainComplex (ModuleCat.{u} (power A B (p+1))) ℕ :=
  CochainComplex.of (stageObjAt D p) (fun q => stageDiff D p q (q+1)) (fun q => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (D.obj p).d (q+1) (q+1+1) ((D.obj p).d q (q+1) x) = 0
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((D.obj p).d_comp_d q (q+1) (q+1+1))) x)

theorem stageComplex_d (p q : ℕ) : (stageComplex D p).d q (q+1) = stageDiff D p q (q+1) :=
  CochainComplex.of_d _ _ _ _

abbrev forgetStage (p : ℕ) : ModuleCat.{u} (power A B (p+1)) ⥤ ModuleCat.{u} A :=
  ModuleCat.restrictScalars (algebraMap A (power A B (p+1)))

def forgetStageComplex (p : ℕ) : Complex A :=
  ((forgetStage (A := A) (B := B) p).mapHomologicalComplex (ComplexShape.up ℕ)).obj (stageComplex D p)

def restrictAt (p q : ℕ) :
    (forgetStage (A := A) (B := B) p).obj (stageObjAt D p q) ≅ (D.obj p).X q := by
  let e : ((forgetStage (A := A) (B := B) p).obj (stageObjAt D p q)) ≃ₗ[A] (D.obj p).X q :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => by
        change actionAt D p q (algebraMap A (power A B (p+1)) a) x =
          (algebraMap A (Module.End A ((D.obj p).X q)) a) x
        rw [(actionAt D p q).commutes] }
  exact e.toModuleIso

/-- Forgetting the reconstructed stage scalar action gives the original
A-linear complex, by identity maps on the underlying elements. -/
def restrictComplex (p : ℕ) : forgetStageComplex D p ≅ D.obj p :=
  HomologicalComplex.Hom.isoOfComponents (restrictAt D p) (by
    intro i j h
    have hij : i+1=j := h
    subst j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    symm
    change (restrictAt D p (i+1)).hom
      ((forgetStage (A := A) (B := B) p).map ((stageComplex D p).d i (i+1)) x) =
        (D.obj p).d i (i+1) ((restrictAt D p i).hom x)
    rw [stageComplex_d]
    rfl)

def cofaceRing (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (p : ℕ) (i : Fin (p+2)) : power A B (p+1) →+* power A B (p+2) :=
  (face A B (p+1) i).toRingHom

abbrev restrictCoface (p : ℕ) (i : Fin (p+2)) :=
  ModuleCat.restrictScalars (cofaceRing A B p i)

abbrev extendCoface (p : ℕ) (i : Fin (p+2)) :=
  ModuleCat.extendScalars (cofaceRing A B p i)

def stageFaceAt (p : ℕ) (i : Fin (p+2)) (q : ℕ) :
    stageObjAt D p q ⟶ (restrictCoface (A := A) (B := B) p i).obj (stageObjAt D (p+1) q) := by
  letI := stageModuleAt D p q
  letI := stageModuleAt D (p+1) q
  letI : Module (power A B (p+1)) ((D.obj (p+1)).X q) :=
    Module.compHom _ (cofaceRing A B p i)
  let f : ((D.obj p).X q) →ₗ[power A B (p+1)] ((D.obj (p+1)).X q) :=
    { toFun := ((D.face p i).f q).hom
      map_add' := map_add ((D.face p i).f q).hom
      map_smul' := fun a x => by
        have h := congrArg (fun (f : D.obj p ⟶ D.obj (p+1)) => (f.f q).hom)
          (D.respects p i a)
        exact DFunLike.congr_fun h x }
  change ModuleCat.of (power A B (p+1)) ((D.obj p).X q) ⟶
    ModuleCat.of (power A B (p+1)) ((D.obj (p+1)).X q)
  exact ModuleCat.ofHom f

/-- Each coface is an actual chain map to the restricted target. -/
def stageFace (p : ℕ) (i : Fin (p+2)) :
    stageComplex D p ⟶
      ((restrictCoface (A := A) (B := B) p i).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (stageComplex D (p+1)) where
  f := stageFaceAt D p i
  comm' q r h := by
    have hr : q+1=r := h
    subst r
    change stageFaceAt D p i q ≫
        (restrictCoface p i).map ((stageComplex D (p+1)).d q (q+1)) =
      (stageComplex D p).d q (q+1) ≫ stageFaceAt D p i (q+1)
    rw [stageComplex_d, stageComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((D.face p i).comm q (q+1))) x

/-- Scalar-extension adjoint of the actual strict chain coface. -/
def stageAdjoint (p : ℕ) (i : Fin (p+2)) :
    ((extendCoface (A := A) (B := B) p i).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (stageComplex D p) ⟶ stageComplex D (p+1) where
  f q := ((ModuleCat.extendRestrictScalarsAdj (cofaceRing A B p i)).homEquiv _ _).symm
    ((stageFace D p i).f q)
  comm' q r h := by
    let e := ModuleCat.extendRestrictScalarsAdj (cofaceRing A B p i)
    change (e.homEquiv _ _).symm ((stageFace D p i).f q) ≫ (stageComplex D (p+1)).d q r =
      (extendCoface p i).map ((stageComplex D p).d q r) ≫
        (e.homEquiv _ _).symm ((stageFace D p i).f r)
    rw [← e.homEquiv_naturality_right_symm, ← e.homEquiv_naturality_left_symm]
    apply congrArg (e.homEquiv _ _).symm
    exact (stageFace D p i).comm q r

end
end GLCAmitsurStageComplex
