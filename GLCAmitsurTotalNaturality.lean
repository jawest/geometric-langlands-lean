import GLCAmitsurEffectiveTotal
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! Functoriality of the actual strict total counit. -/
open CategoryTheory
open scoped TensorProduct BigOperators
namespace GLCAmitsurTotalNaturality
open GLCAmitsurCohomologyRows GLCAmitsurCofaceAlgebra GLCAmitsurStageComplex
  GLCAmitsurEffectiveTotal GLCFirstQuadrantCoordinates
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {D E : Diagram A B}
local notation "up" => ComplexShape.up ℕ

/-- Strict morphisms respect chain cofaces and the stage scalar actions. -/
structure Map (D E : Diagram A B) where
  comp (p : ℕ) : D.obj p ⟶ E.obj p
  face_comm (p : ℕ) (i : Fin (p+2)) : D.face p i ≫ comp (p+1) = comp p ≫ E.face p i
  action_comm (p : ℕ) (a : power A B (p+1)) : D.action p a ≫ comp p = comp p ≫ E.action p a

variable (f : Map D E)

theorem differential_comm (p : ℕ) :
    differential D p ≫ f.comp (p+1) = f.comp p ≫ differential E p := by
  simp only [differential, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul, f.face_comm]

def bicomplexMap : bicomplex D ⟶ bicomplex E where
  f := f.comp
  comm' p r h := by
    have hr : p+1=r := h
    subst r
    change f.comp p ≫ (CochainComplex.of E.obj _ _).d p (p+1) =
      (CochainComplex.of D.obj _ _).d p (p+1) ≫ f.comp (p+1)
    rw [CochainComplex.of_d, CochainComplex.of_d, differential_comm]

def totalMap : total D ⟶ total E :=
  HomologicalComplex₂.total.map (bicomplexMap f) up

theorem totalMap_edge : totalMap f ≫ edge (bicomplex E) = edge (bicomplex D) ≫ f.comp 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  change (bicomplex D).ιTotal up p q n h ≫
      ((totalMap f).f n ≫ project (bicomplex E) 0 n n (Nat.zero_add n)) =
    (bicomplex D).ιTotal up p q n h ≫
      (project (bicomplex D) 0 n n (Nat.zero_add n) ≫ (f.comp 0).f n)
  rw [← Category.assoc _ ((totalMap f).f n), totalMap, HomologicalComplex₂.ιTotal_map]
  cases p with
  | zero =>
    have hq : q=n := by simpa using h
    subst q
    simp only [Category.assoc, ι_project, ι_project_assoc, Category.comp_id, Category.id_comp]
    rfl
  | succ p =>
    have hd := ι_project_other (bicomplex D) (p+1) q 0 n n h (Nat.zero_add n) (Nat.succ_ne_zero _)
    have he := ι_project_other (bicomplex E) (p+1) q 0 n n h (Nat.zero_add n) (Nat.succ_ne_zero _)
    rw [Category.assoc (((bicomplexMap f).f (p+1)).f q), he, ← Category.assoc ((bicomplex D).ιTotal up (p+1) q n h), hd,
      Limits.comp_zero, Limits.zero_comp]

def stageMapAt (p q : ℕ) : stageObjAt D p q ⟶ stageObjAt E p q := by
  letI := stageModuleAt D p q
  letI := stageModuleAt E p q
  let g : (D.obj p).X q →ₗ[power A B (p+1)] (E.obj p).X q :=
    { toFun := ((f.comp p).f q).hom
      map_add' := map_add ((f.comp p).f q).hom
      map_smul' := fun a x => by
        have h := congrArg (fun (g : D.obj p ⟶ E.obj p) => (g.f q).hom) (f.action_comm p a)
        exact DFunLike.congr_fun h x }
  exact ModuleCat.ofHom g

def stageMap (p : ℕ) : stageComplex D p ⟶ stageComplex E p where
  f := stageMapAt f p
  comm' q r h := by
    have hr : q+1=r := h
    subst r
    rw [stageComplex_d, stageComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((f.comp p).comm q (q+1))) x

/-- Natural commutation of the actual scalar-extension counit with
strict diagram morphisms. -/
theorem totalCounit_natural :
    ((ModuleCat.extendScalars (algebraMap A (power A B 1))).mapHomologicalComplex up).map
      (totalMap f) ≫ totalCounit E =
    totalCounit D ≫ stageMap f 0 := by
  apply HomologicalComplex.hom_ext
  intro q
  let adj := ModuleCat.extendRestrictScalarsAdj (algebraMap A (power A B 1))
  change (ModuleCat.extendScalars (algebraMap A (power A B 1))).map ((totalMap f).f q) ≫
    (adj.homEquiv _ _).symm ((totalEdge E).f q) =
    (adj.homEquiv _ _).symm ((totalEdge D).f q) ≫ (stageMap f 0).f q
  rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_right_symm]
  apply congrArg (adj.homEquiv _ _).symm
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact DFunLike.congr_fun (congrArg (fun (g : total D ⟶ E.obj 0) => (g.f q).hom)
    (totalMap_edge f)) x

@[ext] theorem map_ext {f g : Map D E} (h : ∀ p, f.comp p = g.comp p) : f = g := by
  cases f
  cases g
  congr 1
  exact funext h

/-- The category of strict semilinear diagrams and strict morphisms. -/
instance diagramCategory : Category (Diagram A B) where
  Hom := Map
  id X :=
    { comp := fun p => 𝟙 (X.obj p)
      face_comm := fun _ _ => by simp
      action_comm := fun _ _ => by simp }
  comp f g :=
    { comp := fun p => f.comp p ≫ g.comp p
      face_comm := fun p i => by rw [← Category.assoc, f.face_comm, Category.assoc, g.face_comm, Category.assoc]
      action_comm := fun p a => by rw [← Category.assoc, f.action_comm, Category.assoc, g.action_comm, Category.assoc] }
  id_comp f := map_ext (fun p => Category.id_comp (f.comp p))
  comp_id f := map_ext (fun p => Category.comp_id (f.comp p))
  assoc f g h := map_ext (fun p => Category.assoc (f.comp p) (g.comp p) (h.comp p))

def bicomplexFunctor : Diagram A B ⥤ HomologicalComplex₂ (ModuleCat.{u} A) up up where
  obj := bicomplex
  map := bicomplexMap
  map_id _ := HomologicalComplex.hom_ext _ _ (fun _ => rfl)
  map_comp _ _ := HomologicalComplex.hom_ext _ _ (fun _ => rfl)

/-- Functorial strict first-quadrant totalization. -/
def totalFunctor : Diagram A B ⥤ Complex A :=
  bicomplexFunctor ⋙ HomologicalComplex₂.totalFunctor (ModuleCat.{u} A) up up up

def vertexFunctor : Diagram A B ⥤ CochainComplex (ModuleCat.{u} (power A B 1)) ℕ where
  obj D := stageComplex D 0
  map f := stageMap f 0
  map_id _ := by
    apply HomologicalComplex.hom_ext
    intro q
    rfl
  map_comp _ _ := by
    apply HomologicalComplex.hom_ext
    intro q
    rfl

/-- The strict counit, bundled as a natural transformation. -/
def counitNat :
    (totalFunctor : Diagram A B ⥤ Complex A) ⋙
      (ModuleCat.extendScalars (algebraMap A (power A B 1))).mapHomologicalComplex up ⟶
      vertexFunctor where
  app := totalCounit
  naturality := by
    intro X Y f
    exact totalCounit_natural f

/-- On every strict cartesian diagram the counit transformation's
component is a quasi-isomorphism. -/
theorem counitNat_quasiIso [Module.FaithfullyFlat A B] (D : Diagram A B)
    (front : ∀ p, QuasiIso (stageAdjoint D p 0))
    (opposite : QuasiIso (stageAdjoint D 0 1)) :
    QuasiIso ((counitNat : _ ⟶ vertexFunctor).app D) :=
  totalCounit_quasiIso D front opposite

/-- The strict cartesian diagrams on which the counit is effective. -/
def Cartesian : ObjectProperty (Diagram A B) := fun D =>
  (∀ p, QuasiIso (stageAdjoint D p 0)) ∧ QuasiIso (stageAdjoint D 0 1)

/-- The strict counit is a natural isomorphism after any functor
inverting quasi-isomorphisms. This does not identify a derived limit. -/
def localizedCounit [Module.FaithfullyFlat A B] {V : Type u} [Category V]
    (Q : CochainComplex (ModuleCat.{u} (power A B 1)) ℕ ⥤ V)
    (hQ : (HomologicalComplex.quasiIso (ModuleCat.{u} (power A B 1)) up).IsInvertedBy Q) :
    (((Cartesian (A := A) (B := B)).ι ⋙ (totalFunctor ⋙
      (ModuleCat.extendScalars (algebraMap A (power A B 1))).mapHomologicalComplex up)) ⋙ Q) ≅
        (((Cartesian (A := A) (B := B)).ι ⋙ vertexFunctor) ⋙ Q) :=
  let τ := whiskerRight (whiskerLeft (Cartesian (A := A) (B := B)).ι counitNat) Q
  NatIso.ofComponents (fun D => by
    haveI : IsIso (τ.app D) :=
      hQ _ (totalCounit_quasiIso D.obj D.property.1 D.property.2)
    exact asIso (τ.app D)) (fun f => τ.naturality f)

end
end GLCAmitsurTotalNaturality
