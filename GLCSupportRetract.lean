import GLCSupportKan
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open SimplicialCategory HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.FiniteSupport
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open PerfectNerve (Good)
variable {k : Type u} [Field k] {X Y A B : Ch k} {J : Type u}
open CochainComplex.HomComplex TruncatedHom ConnectiveFiber SimplicialModule
variable (F : J → Ch k)

open MonoidalCategory PathExtension EndpointPath
variable {K : SSet.{u}} (A : Ch k)

/-- Corestriction to the simplicial subset of finitely supported maps. -/
def lift (f : K ⟶ (functor A).obj (∐ F))
    (h : ∀ i x, f.app i x ∈ (part F A).obj i) : K ⟶ small F A where
  app i x := ⟨f.app i x,h i x⟩
  naturality _ _ θ := by funext x; exact Subtype.ext (congrFun (f.naturality θ) x)

theorem lift_comparison (f : K ⟶ (functor A).obj (∐ F))
    (h : ∀ i x, f.app i x ∈ (part F A).obj i) :
    lift F A f h ≫ comparison F A = f := rfl

def pre (f : X ⟶ Y) : functor Y ⟶ functor X :=
  whiskerRight (Mapping.act f) (forgetToSSet k)

theorem pre_app (f : X ⟶ Y) (T : Ch k) :
    (pre f).app T = underlyingMap (MappingFiber.restrict k T f) := by
  change underlyingMap ((Mapping.act f).app T) = _
  rw [Mapping.act_app]

abbrev compress (A T : Ch k) := (pre (Mapping.project A)).app T

theorem compress_support (a : Good A) (i : SimplexCategoryᵒᵖ)
    (x : ((functor A).obj (∐ F)).obj i) :
    (compress A (∐ F)).app i x ∈ (part F A).obj i := by
  let p := pre (fieldCohomologyModelMap A)
  let q := pre (fieldCohomologyModelProjection A)
  have e : compress A (∐ F) = p.app (∐ F) ≫ q.app (∐ F) := by
    unfold compress p q
    rw [pre_app,pre_app,pre_app,← Mapping.restrict_project]
    rfl
  rw [e]
  let y := (p.app (∐ F)).app i x
  obtain ⟨s,h⟩ := simplex F (A := model A) a y
  refine ⟨s,((takeAt F (model A) s ≫ q.app ((diagram F).obj s)).app i y),?_⟩
  change (takeAt F (model A) s ≫ q.app _ ≫ (functor A).map (inc F s)).app i y =
    (q.app _).app i y
  rw [← q.naturality,← assoc]
  exact congrArg ((q.app (∐ F)).app i) (h s le_rfl)

def inverse (a : Good A) : (functor A).obj (∐ F) ⟶ small F A :=
  lift F A (compress A _) (compress_support F A a)

theorem inverse_comp (a : Good A) :
    inverse F A a ≫ comparison F A = compress A (∐ F) := rfl

variable (e : (mappingModule k A A) _⦋1⦌)
abbrev motion (T : Ch k) : (functor A).obj T ⊗ I ⟶ (functor A).obj T :=
  Mapping.cylinder T e

theorem motion_natural (f : X ⟶ Y) :
    ((functor A).map f ▷ I) ≫ motion A e Y = motion A e X ≫ (functor A).map f :=
  Mapping.cylinder_natural X e f

def finiteMotion : small F A ⊗ I ⟶ small F A :=
  lift F A ((comparison F A ▷ I) ≫ motion A e (∐ F)) (by
    intro i x
    obtain ⟨s,y,h⟩ := x.1.property
    refine ⟨s,(motion A e _).app i (y,x.2),?_⟩
    have d := congrFun (NatTrans.congr_app (motion_natural A e (inc F s)) i) (y,x.2)
    change (motion A e _).app i ((put F A s).app i y,x.2) = _ at d
    rw [h] at d
    exact d.symm)

theorem motion_compare :
    (comparison F A ▷ I) ≫ motion A e (∐ F) = finiteMotion F A e ≫ comparison F A := rfl

end GLCFoundations.FieldStages.Weights.FiniteSupport
