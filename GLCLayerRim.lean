import GLCLayerBounded
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly.Layer
open scoped Classical
variable {J : Type u} {S X Y K : SSet.{u+1}} {A : K.Subcomplex}
  {n m : ℕ} {t s : SimplexCategoryᵒᵖ}
open FieldStages.Weights (ambient)
variable {k : Type u} [Field k]

/-- Even for a nonembedded attaching map, the image of the boundary
has dimension below n. -/
theorem range_bound (a : K ⟶ S) (h : ∀ m, ∀ _ : K.nonDegenerate m, m < n) (m : ℕ)
    (z : (Subpresheaf.range a : SSet).nonDegenerate m) : m < n := by
  obtain ⟨y,ey⟩ := z.val.property
  obtain ⟨l,θ,_,u,rfl⟩ := K.exists_nonDegenerate (n := m) y
  by_contra! e
  apply z.property
  refine ⟨l,lt_of_lt_of_le (h l u) e,θ,(Subpresheaf.toRange a).app _ u.val,Subtype.ext ?_⟩
  exact (congrFun (a.naturality θ.op) u.val).symm.trans ey

theorem range_below (a : K ⟶ S) (h : ∀ m, ∀ _ : K.nonDegenerate m, m < n) :
    Subpresheaf.range a ≤ below S n := by
  rintro t _ ⟨z,rfl⟩
  obtain ⟨l,θ,_,y,rfl⟩ := K.exists_nonDegenerate (n := t.unop.len) z
  exact ⟨l,h l y,θ,a.app _ y.val,(congrFun (a.naturality θ.op) y.val).symm⟩

theorem rim_range_finite (a : (∂Δ[n] : SSet.{u+1}) ⟶ S) (m : ℕ) :
    Finite ((Subpresheaf.range a : SSet).nonDegenerate m) := by
  haveI : Finite ((∂Δ[n] : SSet.{u+1}) _⦋m⦌) := by
    apply Finite.of_injective (rimFun (m := m) (n := n))
    intro x y e
    apply Subtype.ext
    apply ULift.ext
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ e)
  haveI : Finite ((Subpresheaf.range a : SSet) _⦋m⦌) := by
    apply Finite.of_surjective ((Subpresheaf.toRange a).app (op ⦋m⦌))
    rintro ⟨z,y,h⟩
    exact ⟨y,Subtype.ext h⟩
  infer_instance

theorem rim_range_colimit (a : (∂Δ[n] : SSet.{u+1}) ⟶ S)
    (d : (Subpresheaf.range a : SSet) ⟶ ambient k) : HasColimit d := by
  apply bounded_colimit d n _ (range_bound a rim_bound)
  intro m _
  haveI := rim_range_finite a m
  infer_instance

end GLCFoundations.CoherentNerve.Cocones.Assembly.Layer
