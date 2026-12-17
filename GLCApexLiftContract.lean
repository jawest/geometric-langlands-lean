import GLCApexLiftPath

/-! # Contract the endpoint pullback for the full mapping-out comparison -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Transport
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule

variable {k : Type u} [Field k] (T X : Ch k) {m n p q : ℕ} {t s : SimplexCategoryᵒᵖ}
open Cocones.Assembly PathExtension EndpointPath
open Span.Under (Malcev pathFiber pairPath pathMap baseMap pairPath_base pairPath_run path_ext)
open ConeTrack (rightIso rightDeformation intoRight fromRight intoRight_fromRight)

variable (v : (fiber T X) _⦋0⦌)

theorem detect {B : SSet.{u+1}} {a b : B ⟶ pathsAt T X v}
    (e : a ≫ top T X v = b ≫ top T X v)
    (h : a ≫ forget T X v = b ≫ forget T X v) : a = b := by
  apply pullback.hom_ext e
  have g := congrArg (fun z => z ≫ pullback.snd (j T X) (Span.Under.finalValue v)) h
  simp only [Category.assoc,forget,pullback.lift_snd] at g
  exact g

theorem paths_pointed :
    ∃ (p : 𝟙_ SSet ⟶ pathsAt T X v) (H : pathsAt T X v ⊗ I ⟶ pathsAt T X v),
      p ≫ top T X v = Span.Under.fixed v _ ≫ Sweep.recover T X ≫ ins T X ∧
      endpoint _ 0 ≫ H = ChosenFiniteProducts.toUnit _ ≫ p ∧ endpoint _ 1 ≫ H = 𝟙 _ := by
  let c := (split T X).center v
  let F := (split T X).contract v
  have u : endpoint _ 0 ≫ F = ChosenFiniteProducts.toUnit _ ≫ c := (split T X).contract_start v
  have w : endpoint _ 1 ≫ F = 𝟙 _ := (split T X).contract_end v
  let D := (top T X v ▷ I) ≫ rightDeformation k (model X) T
  let G := (forget T X v ▷ I) ≫ F
  let A := c ≫ thin T X v ≫ ins T X
  let r := rectify T X v A c
  let L := rectify T X v D G
  have e : ins T X ≫ red T X = 𝟙 _ := intoRight_fromRight k _ _
  have d₀ : endpoint _ 0 ≫ D = top T X v ≫ red T X ≫ ins T X := by
    unfold D
    rw [← Category.assoc,show endpoint _ 0 ≫ (top T X v ▷ I) = top T X v ≫ endpoint _ 0 from rfl,
      Category.assoc,ConeTrack.rightDeformation_start]
  have d₁ : endpoint _ 1 ≫ D = top T X v := by
    unfold D
    rw [← Category.assoc,show endpoint _ 1 ≫ (top T X v ▷ I) = top T X v ≫ endpoint _ 1 from rfl,
      Category.assoc,ConeTrack.rightDeformation_end,Category.comp_id]
  have g₀ : endpoint _ 0 ≫ G = ChosenFiniteProducts.toUnit _ ≫ c := by
    unfold G
    rw [← Category.assoc,show endpoint _ 0 ≫ (forget T X v ▷ I) = forget T X v ≫ endpoint _ 0 from rfl,
      Category.assoc,u];rfl
  have g₁ : endpoint _ 1 ≫ G = forget T X v := by
    unfold G
    rw [← Category.assoc,show endpoint _ 1 ≫ (forget T X v ▷ I) = forget T X v ≫ endpoint _ 1 from rfl,
      Category.assoc,w,Category.comp_id]
  have ar : r ≫ top T X v = A := by
    unfold r
    rw [rect_top]
    apply NatTrans.ext
    funext t x
    have h : A ≫ red T X ≫ ins T X = A := by
      simp only [A,Category.assoc,← Category.assoc (ins T X) (red T X),e,Category.id_comp]
    change (onRight T X).op (A.app t x) ((A ≫ red T X ≫ ins T X).app t x) (A.app t x) = _
    rw [h,Malcev.left]
  have ca : c ≫ thin T X v = Span.Under.fixed v _ ≫ Sweep.recover T X :=
    pairPath_base _ _ _ _ _ _
  have ra : r ≫ top T X v = Span.Under.fixed v _ ≫ Sweep.recover T X ≫ ins T X := by
    rw [ar];unfold A;rw [← Category.assoc,ca,Category.assoc]
  refine ⟨r,L,ra,detect T X v ?_ ?_,detect T X v ?_ ?_⟩
  · rw [Category.assoc,Category.assoc,ar]
    unfold L
    rw [rect_top]
    apply NatTrans.ext
    funext t x
    change (onRight T X).op ((endpoint _ 0 ≫ D).app t x)
      (((endpoint _ 0 ≫ D) ≫ red T X ≫ ins T X).app t x)
      (((endpoint _ 0 ≫ G) ≫ thin T X v ≫ ins T X).app t x) = _
    rw [d₀,g₀]
    simp only [Category.assoc,← Category.assoc (ins T X) (red T X),e,Category.id_comp,Malcev.left]
    rfl
  · unfold L r
    rw [Category.assoc,Category.assoc,rect_forget,rect_forget,g₀]
  · unfold L
    rw [Category.assoc,rect_top,Category.id_comp]
    apply NatTrans.ext
    funext t x
    change (onRight T X).op ((endpoint _ 1 ≫ D).app t x)
      (((endpoint _ 1 ≫ D) ≫ red T X ≫ ins T X).app t x)
      (((endpoint _ 1 ≫ G) ≫ thin T X v ≫ ins T X).app t x) = _
    rw [d₁,g₁,← Category.assoc (forget T X v),forget_top,Category.assoc,Malcev.right]
  · unfold L
    rw [Category.assoc,rect_forget,g₁,Category.id_comp]

theorem paths_contractible : Reflection.contracts (pathsAt T X v) := by
  obtain ⟨p,H,_,l,r⟩ := paths_pointed T X v
  exact ⟨p,H,l,r⟩

end GLCFoundations.FieldStages.Weights.Transport
