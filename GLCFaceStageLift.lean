import GLCFaceStageExtension

/-! A compatible A-linear evaluation has a strict stage-linear adjoint
out of the freely extended faces-only coefficient diagram. -/
open CategoryTheory
open scoped TensorProduct
namespace GLCFaceStageLift
open GLCSimplexFaces GLCFaceStageExtension GLCAmitsurCohomologyRows
open GLCAmitsurStageComplex GLCAmitsurCanonicalDiagram GLCAmitsurCanonicalFunctor
open GLCAmitsurTotalNaturality GLCAmitsurCofaceAlgebra
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (U : Faces ⥤ Complex A) (D : Diagram A B)

/-- The compatibility needed on the generating cofaces. -/
structure CoefficientCone where
  app (p : ℕ) : U.obj (level p) ⟶ D.obj p
  natural (p : ℕ) (i : Fin (p+2)) :
    U.map (GLCSimplexFaces.face p i) ≫ app (p+1) = app p ≫ D.face p i

variable {U D} (η : CoefficientCone U D)

def bilinear (p q : ℕ) :
    power A B (p+1) →ₗ[A] (U.obj (level p)).X q →ₗ[A] (D.obj p).X q where
  toFun b := (actionAt D p q b).comp ((η.app p).f q).hom
  map_add' a b := by
    apply LinearMap.ext
    intro x
    change actionAt D p q (a+b) (((η.app p).f q) x) = _
    simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply]
  map_smul' r b := by
    apply LinearMap.ext
    intro x
    change actionAt D p q (r • b) (((η.app p).f q) x) = _
    rw [map_smul]
    rfl

def liftAt (p q : ℕ) :
    (obj (B := B) (U.obj (level p)) p).X q ⟶ (D.obj p).X q :=
  ModuleCat.ofHom (TensorProduct.lift (bilinear η p q))

theorem liftAt_tmul (p q : ℕ) (b : power A B (p+1)) (x : (U.obj (level p)).X q) :
    liftAt η p q (b ⊗ₜ[A] x) = (D.action p b).f q ((η.app p).f q x) := rfl

def liftAtStage (p : ℕ) : obj (B := B) (U.obj (level p)) p ⟶ D.obj p where
  f q := liftAt η p q
  comm' q r _ := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro b x
    change (D.obj p).d q r (liftAt η p q (b ⊗ₜ[A] x)) =
      liftAt η p r (b ⊗ₜ[A] (U.obj (level p)).d q r x)
    rw [liftAt_tmul, liftAt_tmul]
    have h₁ := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((D.action p b).comm q r))
      ((η.app p).f q x)
    have h₂ := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((η.app p).comm q r)) x
    change (D.obj p).d q r ((D.action p b).f q ((η.app p).f q x)) =
      (D.action p b).f r ((D.obj p).d q r ((η.app p).f q x)) at h₁
    change (D.obj p).d q r ((η.app p).f q x) = (η.app p).f r ((U.obj (level p)).d q r x) at h₂
    rw [h₁,h₂]

theorem lift_face (p : ℕ) (i : Fin (p+2)) :
    twistFace (B := B) U p i ≫ liftAtStage η (p+1) = liftAtStage η p ≫ D.face p i := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro b x
  let b' := GLCAmitsurCofaceAlgebra.face A B (p+1) i b
  change liftAt η (p+1) q (b' ⊗ₜ[A] (U.map (GLCSimplexFaces.face p i)).f q x) =
    (D.face p i).f q (liftAt η p q (b ⊗ₜ[A] x))
  rw [liftAt_tmul, liftAt_tmul]
  have hn := DFunLike.congr_fun (congrArg (fun f => (f.f q).hom) (η.natural p i)) x
  have hs := DFunLike.congr_fun (congrArg (fun f => (f.f q).hom) (D.respects p i b))
    ((η.app p).f q x)
  change (η.app (p+1)).f q ((U.map (GLCSimplexFaces.face p i)).f q x) =
      (D.face p i).f q ((η.app p).f q x) at hn
  change (D.face p i).f q ((D.action p b).f q ((η.app p).f q x)) =
    (D.action (p+1) b').f q ((D.face p i).f q ((η.app p).f q x)) at hs
  rw [hn,hs]

theorem lift_action (p : ℕ) (b : power A B (p+1)) :
    action (U.obj (level p)) p b ≫ liftAtStage η p =
      liftAtStage η p ≫ D.action p b := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro c x
  change liftAt η p q ((b*c) ⊗ₜ[A] x) = (D.action p b).f q (liftAt η p q (c ⊗ₜ[A] x))
  rw [liftAt_tmul, liftAt_tmul, map_mul]
  rfl

def lift : Map (twist (B := B) U) D where
  comp := liftAtStage η
  face_comm := lift_face η
  action_comm := lift_action η

end
end GLCFaceStageLift
