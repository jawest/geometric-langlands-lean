import GLCSupportParameter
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
open Spaces.Straight (vary vary_pre vary_post vary_end vary_restrict restrict_comp)
open scoped Spaces SSet.modelCategoryQuillen

theorem backwards (A : Ch k) :
    ∃ e : (mappingModule k A A) _⦋1⦌, ∀ T : Ch k,
      endpoint _ 0 ≫ motion A e T = compress A T ∧
      endpoint _ 1 ≫ motion A e T = 𝟙 _ := by
  obtain ⟨z,h,g⟩ := (homotopy_iff_mappingEdge k (Mapping.project A) (𝟙 A)).mp
    ⟨(fieldCohomologyModelHomotopy A).symm⟩
  rw [mappingSimplicialCategory_vertex] at h g
  let e : (mappingModule k A A) _⦋1⦌ := z
  refine ⟨e,fun T => ⟨?_,?_⟩⟩
  · refine (Mapping.cylinder_endpoint T e 0 (Mapping.project A) h).trans ?_
    rw [compress,pre_app]
  refine (Mapping.cylinder_endpoint T e 1 (𝟙 A) g).trans ?_
  rw [Mapping.restrict_id]
  rfl

theorem reversed (a : Good A) :
    ∃ H : (functor A).obj (∐ F) ⊗ I ⟶ (functor A).obj (∐ F),
    ∃ L : small F A ⊗ I ⟶ small F A,
      endpoint _ 0 ≫ H = inverse F A a ≫ comparison F A ∧
      endpoint _ 1 ≫ H = 𝟙 _ ∧
      endpoint _ 0 ≫ L = comparison F A ≫ inverse F A a ∧
      endpoint _ 1 ≫ L = 𝟙 _ ∧
      (comparison F A ▷ I) ≫ H = L ≫ comparison F A := by
  obtain ⟨e,p⟩ := backwards A
  obtain ⟨h,g⟩ := p (∐ F)
  refine ⟨motion A e _,finiteMotion F A e,h,g,?_,?_,motion_compare F A e⟩
  · rw [← cancel_mono (comparison F A),assoc,← motion_compare,← assoc,
      show endpoint _ 0 ≫ (comparison F A ▷ I) = comparison F A ≫ endpoint _ 0 from rfl,
      assoc,h,assoc,inverse_comp]
  rw [← cancel_mono (comparison F A),assoc,← motion_compare,← assoc,
    show endpoint _ 1 ≫ (comparison F A ▷ I) = comparison F A ≫ endpoint _ 1 from rfl,
    assoc,g,comp_id,id_comp]

theorem restrict_id (X Y : SSet.{u}) : Spaces.restrict (𝟙 X) Y = 𝟙 _ := by
  apply Spaces.Straight.read_inj
  have h := Spaces.Straight.read_restrict (𝟙 (Spaces.maps X Y)) (𝟙 X)
  rw [id_comp,MonoidalCategory.whiskerLeft_id,id_comp] at h
  exact h

variable {P Y : SSet.{u}}

/-- Restriction to the strict union lifts every simplicial parameter
subcomplex, including boundaries. The two tracks must agree on the nose
for this relative argument. -/
theorem extension (a : Good A) [SSet.KanComplex Y] (Q : P.Subcomplex)
    (f : P ⟶ Spaces.maps (small F A) Y)
    (g : (Q : SSet) ⟶ Spaces.maps ((functor A).obj (∐ F)) Y)
    (w : Q.ι ≫ f = g ≫ Spaces.restrict (comparison F A) Y) :
    ∃ d : P ⟶ Spaces.maps ((functor A).obj (∐ F)) Y,
      d ≫ Spaces.restrict (comparison F A) Y = f ∧ Q.ι ≫ d = g := by
  obtain ⟨H,L,h0,h1,l0,l1,c⟩ := reversed F a
  let p := Spaces.restrict (comparison F A) Y
  letI : HomotopicalAlgebra.Fibration p := Spaces.restriction_fibration _ _
  let v := f ≫ Spaces.restrict (inverse F A a) Y
  have r : v ≫ p = endpoint _ 0 ≫ vary f L := by
    rw [vary_end,l0]
    unfold v p
    rw [assoc,restrict_comp]
  have s : vary g H ≫ p = (Q.ι ▷ I) ≫ vary f L := by
    unfold p
    rw [vary_pre,w,vary_post,vary_restrict,c]
  have t : endpoint _ 0 ≫ vary g H = Q.ι ≫ v := by
    unfold v
    rw [vary_end,h0,← assoc,w,assoc,restrict_comp]
  obtain ⟨d,hd,_,e⟩ := Cylinder.lift (Spaces.Straight.left p) Q (vary f L) v (vary g H)
    (fun i x => congrFun (NatTrans.congr_app r i) x)
    (fun i x u => congrFun (NatTrans.congr_app s i) (x,u))
    (fun i x => congrFun (NatTrans.congr_app t i) x)
  refine ⟨endpoint _ 1 ≫ d,?_,?_⟩
  · change (endpoint _ 1 ≫ d) ≫ p = _
    rw [assoc,hd,vary_end,l1,restrict_id,comp_id]
  have u : Q.ι ≫ endpoint _ 1 ≫ d = endpoint _ 1 ≫ vary g H :=
    NatTrans.ext (funext fun i => funext fun x => e i x (CoherentNerve.Span.clock i 1))
  rw [u,vary_end,h1,restrict_id,comp_id]

end GLCFoundations.FieldStages.Weights.FiniteSupport
