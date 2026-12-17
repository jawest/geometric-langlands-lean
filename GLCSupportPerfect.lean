import GLCSupportRetract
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

theorem motion_endpoints (A : Ch k) :
    ∃ e : (mappingModule k A A) _⦋1⦌, ∀ T : Ch k,
      endpoint _ 0 ≫ motion A e T = 𝟙 _ ∧
      endpoint _ 1 ≫ motion A e T = compress A T := by
  obtain ⟨z,h,g⟩ := (homotopy_iff_mappingEdge k (𝟙 A) (Mapping.project A)).mp
    ⟨fieldCohomologyModelHomotopy A⟩
  rw [mappingSimplicialCategory_vertex] at h g
  let e : (mappingModule k A A) _⦋1⦌ := z
  refine ⟨e,fun T => ⟨?_,?_⟩⟩
  · refine (Mapping.cylinder_endpoint T e 0 (𝟙 A) h).trans ?_
    rw [Mapping.restrict_id]
    rfl
  refine (Mapping.cylinder_endpoint T e 1 (Mapping.project A) g).trans ?_
  rw [compress,pre_app]

/-- The ordinary colimit comparison for any perfect representative is a
simplicial homotopy equivalence of Kan complexes. Both homotopies are
restrictions of the same motion, natural in the target. -/
theorem perfect (a : Good A) :
    ∃ H : (functor A).obj (∐ F) ⊗ I ⟶ (functor A).obj (∐ F),
    ∃ L : small F A ⊗ I ⟶ small F A,
      endpoint _ 0 ≫ H = 𝟙 _ ∧
      endpoint _ 1 ≫ H = inverse F A a ≫ comparison F A ∧
      endpoint _ 0 ≫ L = 𝟙 _ ∧
      endpoint _ 1 ≫ L = comparison F A ≫ inverse F A a ∧
      (comparison F A ▷ I) ≫ H = L ≫ comparison F A := by
  obtain ⟨e,p⟩ := motion_endpoints A
  obtain ⟨h,g⟩ := p (∐ F)
  refine ⟨motion A e _,finiteMotion F A e,h,g,?_,?_,motion_compare F A e⟩
  · rw [← cancel_mono (comparison F A),assoc,← motion_compare,← assoc,
      show endpoint _ 0 ≫ (comparison F A ▷ I) = comparison F A ≫ endpoint _ 0 from rfl,
      assoc,h,comp_id,id_comp]
  rw [← cancel_mono (comparison F A),assoc,← motion_compare,← assoc,
    show endpoint _ 1 ≫ (comparison F A ▷ I) = comparison F A ≫ endpoint _ 1 from rfl,
    assoc,g,assoc,inverse_comp]

/-- A single simplicial homotopy makes a finite parameter land in one
stage. On any part already in a stage, the entire motion stays there. -/
theorem perfect_parameter (a : Good A) {K : SSet.{u}}
    (fin : Finite (Σ m, K.nonDegenerate m)) (f : K ⟶ (functor A).obj (∐ F)) :
    ∃ s, ∃ y : K ⟶ (functor A).obj ((diagram F).obj s),
    ∃ H : K ⊗ I ⟶ (functor A).obj (∐ F),
      endpoint K 0 ≫ H = f ∧ endpoint K 1 ≫ H = y ≫ put F A s ∧
      ∀ {L : SSet.{u}} (j : L ⟶ K) (t : Finset J)
        (g : L ⟶ (functor A).obj ((diagram F).obj t)), j ≫ f = g ≫ put F A t →
        ∃ R : L ⊗ I ⟶ (functor A).obj ((diagram F).obj t),
          (j ▷ I) ≫ H = R ≫ put F A t ∧ endpoint _ 0 ≫ R = g := by
  obtain ⟨e,p⟩ := motion_endpoints A
  obtain ⟨s,h⟩ := small_uniform F A fin (f ≫ inverse F A a)
  refine ⟨s,(f ≫ inverse F A a) ≫ comparison F A ≫ takeAt F A s,
    (f ▷ I) ≫ motion A e _,?_,?_,?_⟩
  · rw [← assoc,show endpoint K 0 ≫ (f ▷ I) = f ≫ endpoint _ 0 from rfl,assoc,(p _).1,comp_id]
  · have l := congrArg (· ≫ comparison F A) (h s le_rfl)
    simp only [assoc,enter_comp,inverse_comp] at l
    rw [← assoc,show endpoint K 1 ≫ (f ▷ I) = f ≫ endpoint _ 1 from rfl,assoc,(p _).2]
    simp only [assoc,inverse_comp]
    exact l.symm
  intro L j t g w
  refine ⟨(g ▷ I) ≫ motion A e _,?_,?_⟩
  · rw [← assoc,← MonoidalCategory.comp_whiskerRight,w,MonoidalCategory.comp_whiskerRight,
      assoc,put,motion_natural,assoc]
  rw [← assoc,show endpoint L 0 ≫ (g ▷ I) = g ≫ endpoint _ 0 from rfl,assoc,(p _).1,comp_id]

end GLCFoundations.FieldStages.Weights.FiniteSupport
