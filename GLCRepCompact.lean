import GLCRepTarget
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Presentation
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule PathExtension EndpointPath
open Cocones.Assembly Transport
variable {k : Type u} [Field k] (X : Ch k) {A B : Ch k} {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
open CategoryTheory.Category
open Mapping (maps Space total leg erasedColimit erased compareMap)
open ConeTrack (rightMaps rightIso)
variable (A : Ch k)

/-! # The perfect-source comparison for the actual transported cocone -/
variable {A}
abbrev undoApex (a : PerfectNerve.Good A) : Space A X ⟶ unionSpace X A :=
  send A (fieldCohomologyModelProjection X) ≫ underlyingMap (Mapping.back X a)

theorem split_target :
    send A (fieldCohomologyModelMap X) ≫ send A (fieldCohomologyModelProjection X) = 𝟙 _ := by
  rw [send,send,← CategoryTheory.Functor.map_comp,fieldCohomologyModelMap_projection]
  exact ((maps A) ⋙ forgetToSSet k).map_id _

theorem affine_join {L M : SSet.{u}} (p : Span.Under.Malcev M)
    {f g h : L ⟶ M} (U V : L ⊗ I ⟶ M) (l : endpoint _ 0 ≫ U = f)
    (r : endpoint _ 1 ≫ U = g) (l' : endpoint _ 0 ≫ V = g) (r' : endpoint _ 1 ≫ V = h) :
    ∃ W : L ⊗ I ⟶ M, endpoint _ 0 ≫ W = f ∧ endpoint _ 1 ≫ W = h := by
  refine ⟨p.combine U (hold L ≫ g) V,?_,?_⟩ <;> apply NatTrans.ext <;> funext t x
  · change p.op ((endpoint _ 0 ≫ U).app t x) (g.app t x) ((endpoint _ 0 ≫ V).app t x) = _
    rw [l,l'];exact p.right _ _
  change p.op ((endpoint _ 1 ≫ U).app t x) (g.app t x) ((endpoint _ 1 ≫ V).app t x) = _
  rw [r,r'];exact p.left _ _

theorem apex_equivalence (a : PerfectNerve.Good A) :
    (∃ H : unionSpace X A ⊗ I ⟶ unionSpace X A,
      endpoint _ 0 ≫ H = 𝟙 _ ∧ endpoint _ 1 ≫ H = applyApex X A ≫ undoApex X a) ∧
    (∃ K : Space A X ⊗ I ⟶ Space A X,
      endpoint _ 0 ≫ K = 𝟙 _ ∧ endpoint _ 1 ≫ K = undoApex X a ≫ applyApex X A) := by
  obtain ⟨U,V,l,r,m,n,_⟩ := Mapping.perfect_transport X a
  obtain ⟨W,g,h⟩ := target_transport X A
  refine ⟨⟨U,l,?_⟩,?_⟩
  · rw [applyApex,undoApex,assoc,← assoc (send _ _),split_target,id_comp]
    exact r
  let f : Space A X ⟶ Space A (model X) := send A (fieldCohomologyModelProjection X)
  let b : Space A (model X) ⟶ Space A X := send A (fieldCohomologyModelMap X)
  have v (i : Fin 2) :
      endpoint _ i ≫ (f ▷ I) ≫ V ≫ b = f ≫ (endpoint _ i ≫ V) ≫ b := by
    rw [← assoc,show endpoint _ i ≫ (f ▷ I) = f ≫ endpoint _ i from rfl,assoc,assoc]
  refine affine_join (ConeTrack.moduleMalcev k (mappingModule k A X)) W ((f ▷ I) ≫ V ≫ b) g h ?_ ?_
  · rw [v,m,id_comp]
  rw [v,n,undoApex,applyApex,assoc,assoc]

end GLCFoundations.FieldStages.Weights.Presentation
