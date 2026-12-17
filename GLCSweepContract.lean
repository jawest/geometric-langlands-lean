import GLCSweepAffine

/-! # One simplicial homotopy to the strict mapping space -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sweep
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {k : Type u} [Field k] (T X : Ch k) {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {p q l r : ℕ}
variable (c : (fiber T X) _⦋n⦌) (d : StringOf X p)
  {i i' : V.{u} p} {j j' : V.{u} n}

open PathExtension EndpointPath
abbrev maps := SSet.uliftFunctor.{u+1}.obj (BK.whole T X)
def recover : fiber T X ⟶ maps T X :=
  compare T X ≫ SSet.uliftFunctor.{u+1}.map (BK.back T X)

theorem recover_strict : strictFamily T X ≫ recover T X = 𝟙 _ := by
  rw [recover,← Category.assoc,compare_strict,← CategoryTheory.Functor.map_comp,
    BK.forward_back,CategoryTheory.Functor.map_id]

def slide : fiber T X ⊗ I ⟶ fiber T X where
  app t w :=
    let z := (compare T X).app t w.1
    (sectionMap T X).app t (ULift.up (BK.move T X z.down (ULift.up w.2.down)))
  naturality := by
    intro t s θ
    funext w
    have h := congrFun ((compare T X).naturality θ) w.1
    change (compare T X).app s ((fiber T X).map θ w.1) = _ at h
    let v := (compare T X).app t w.1
    change (sectionMap T X).app s (ULift.up (BK.move T X
      ((compare T X).app s ((fiber T X).map θ w.1)).down _)) = _
    rw [h]
    exact (congrArg ((sectionMap T X).app s) (congrArg ULift.up
      (congrFun ((BK.cylinder T X).naturality θ) (v.down,ULift.up w.2.down)))).trans
        (congrFun ((sectionMap T X).naturality θ) (ULift.up (BK.move T X v.down (ULift.up w.2.down))))

theorem slide_zero : endpoint _ 0 ≫ slide T X = compare T X ≫ sectionMap T X := by
  apply NatTrans.ext
  funext s w
  exact congrArg ((sectionMap T X).app s) (congrArg ULift.up
    (congrFun (NatTrans.congr_app (BK.cylinder_zero T X) s) ((compare T X).app s w).down))

theorem slide_one : endpoint _ 1 ≫ slide T X = recover T X ≫ strictFamily T X := by
  apply NatTrans.ext
  funext s w
  exact congrArg ((sectionMap T X).app s) (congrArg ULift.up
    (congrFun (NatTrans.congr_app (BK.cylinder_one T X) s) ((compare T X).app s w).down))

def contract : fiber T X ⊗ I ⟶ fiber T X where
  app t w := affine T X (n := t.unop.len) ((cylinder T X).app t w) ((slide T X).app t w)
    ((compare T X ≫ sectionMap T X).app t w.1)
  naturality := by
    intro s t θ
    funext w
    dsimp only [types_comp_apply]
    rw [FunctorToTypes.naturality,FunctorToTypes.naturality]
    have h := FunctorToTypes.naturality _ _ (compare T X ≫ sectionMap T X) θ w.1
    exact (congrArg (affine T X (n := t.unop.len) _ _) h).trans
      (affine_pull T X (n := s.unop.len) _ _ _ (arr θ.unop))

theorem contract_zero : endpoint _ 0 ≫ contract T X = 𝟙 _ := by
  apply NatTrans.ext
  funext s x
  change affine T X (n := s.unop.len) ((endpoint _ 0 ≫ cylinder T X).app s x)
    ((endpoint _ 0 ≫ slide T X).app s x) ((compare T X ≫ sectionMap T X).app s x) = _
  rw [start,slide_zero,second_cancel]

theorem contract_one : endpoint _ 1 ≫ contract T X = recover T X ≫ strictFamily T X := by
  apply NatTrans.ext
  funext s x
  change affine T X (n := s.unop.len) ((endpoint _ 1 ≫ cylinder T X).app s x)
    ((endpoint _ 1 ≫ slide T X).app s x) ((compare T X ≫ sectionMap T X).app s x) = _
  rw [finish,slide_one,first_cancel]

theorem contract_relative : (strictFamily T X ▷ I) ≫ contract T X = hold _ ≫ strictFamily T X := by
  apply NatTrans.ext
  funext t w
  let f := strictFamily T X
  have e := congrFun (NatTrans.congr_app (compare_strict T X) t) w.1
  change (compare T X).app t (f.app t w.1) = _ at e
  change affine T X (n := t.unop.len) (((strictFamily T X ▷ I) ≫ cylinder T X).app t w)
    ((sectionMap T X).app t (ULift.up (BK.move T X ((compare T X).app t (f.app t w.1)).down
      (ULift.up w.2.down)))) ((sectionMap T X).app t ((compare T X).app t (f.app t w.1))) = _
  rw [relative_strict,e]
  exact (congrArg (fun z => affine T X (n := t.unop.len) (f.app t w.1)
    ((sectionMap T X).app t (ULift.up z)) (f.app t w.1))
    (BK.relative T X w.1.down (ULift.up w.2.down))).trans
      (second_cancel T X (n := t.unop.len) (f.app t w.1) (f.app t w.1))

end GLCFoundations.FieldStages.Weights.Sweep
