import GLCWindowProduct
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Windows
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open FieldStages.Weights.Discard (comp constAt triple strict_pair)
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Filter


theorem post_twice (f : X ⟶ Y) (g : Y ⟶ T) (x : (sHom A X).obj t) :
    post g (post f x) = post (f ≫ g) x := by
  rw [post_comp,post_comp,post_comp,triple,strict_pair]

theorem post_one (x : (sHom A X).obj t) : post (𝟙 X) x = x := by
  rw [post_comp,constAt,eHomEquiv_id]
  exact congrFun (NatTrans.congr_app (e_comp_id SSet A X) t) x

def bundle (h : flat T) (x : I → (sHom A T).obj t) := (simplices h x).choose

theorem detail (h : flat T) (x : I → (sHom A T).obj t) (i : I) :
    post (projection h i) (bundle h x) = x i := (simplices h x).choose_spec.1 i

theorem jointly (h : flat T) {x y : (sHom A (power I T)).obj t}
    (e : ∀ i : I, post (projection h i) x = post (projection h i) y) : x = y :=
  (simplices h (fun i => post (projection h i) y)).unique e (fun _ => rfl)

variable [SemilatticeSup I] [Nonempty I]
/-- This choice only uses the first branch on variable cross-block values.
The fallback is useful for the fixed base simplex. -/
def collect (x : I → (sHom A T).obj t) : (sHom A T).obj t :=
  if h : flat T then post (sample I h) (bundle h x) else x (Classical.arbitrary I)

theorem collect_const (x : (sHom A T).obj t) : collect (fun _ : I => x) = x := by
  unfold collect
  split
  next h =>
    have e : bundle h (fun _ : I => x) = post (diagonal I h) x := by
      apply jointly h
      intro i
      rw [detail,post_twice,show diagonal I h ≫ projection h i = 𝟙 _ by ext1 n;rfl,post_one]
    rw [e,post_twice,diag_sample,post_one]
  rfl

theorem collect_eq (h : flat T) {x y : I → (sHom A T).obj t}
    (e : ∀ᶠ i in atTop, x i = y i) : collect x = collect y := by
  obtain ⟨i,hi⟩ := eventually_atTop.1 e
  have u : post (mask i T) (bundle h x) = post (mask i T) (bundle h y) := by
    apply jointly h
    intro j
    rw [post_twice,post_twice,mask_proj,detail,detail,hi _ le_sup_left]
  simp only [collect,dif_pos h]
  simpa only [post_twice,mask_sample] using congrArg (post (A := A) (t := t) (sample I h)) u

theorem post_nat (f : X ⟶ Y) (x : (sHom A X).obj t) (θ : t ⟶ s) :
    post f ((sHom A X).map θ x) = (sHom A Y).map θ (post f x) :=
  congrFun (SimplicialModule.underlyingMap (FiberCone.push k A f) |>.naturality θ) x

theorem collect_nat (x : I → (sHom A T).obj t) (θ : t ⟶ s) :
    collect (fun i => (sHom A T).map θ (x i)) = (sHom A T).map θ (collect x) := by
  unfold collect
  split
  next h =>
    rw [← post_nat]
    apply congrArg
    apply jointly h
    intro i
    rw [detail,post_nat,detail]
  rfl

theorem collect_comp (a : (sHom A B).obj t) (x : I → (sHom B T).obj t) :
    collect (fun i => comp a (x i)) = comp a (collect x) := by
  unfold collect
  split
  next h =>
    have c : bundle h (fun i => comp a (x i)) = comp a (bundle h x) := by
      apply jointly h
      intro i
      rw [detail,post_comp,triple,← post_comp,detail]
    rw [c,post_comp,triple,post_comp]
  rfl

end GLCFoundations.FilteredField.Windows
