import GLCOrdAttach

/-! Use a single inner horn lift to extend across the chosen simplex
and every one of its degeneracies. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Ordinal
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly Cocones.Lifting
open SimplicialModule.Boundary
variable {n m l : ℕ} {s t : SimplexCategoryᵒᵖ} {S K E : SSet.{u}}
variable {D : naturals.{u}.Subcomplex} {p : E ⟶ K} {b : naturals ⟶ K}

/-- Only horns in dimension at least two with the missing face
strictly inside the indexing block are used. -/
def Inner (p : E ⟶ K) : Prop :=
  ∀ {n : ℕ} {i : Fin (n+3)}, 0 < i → i < Fin.last (n+2) →
    ∀ (w : Horn E i) (y : K _⦋n+2⦌), (w.map p).Matches y →
      ∃ z, w.Matches z ∧ p.app _ z = y

namespace Attachment
variable (v : Part p b) (a : Attachment v.dom n)

def horn : Horn E a.i where
  face j := v.val _ (a.old j)
  compat := by
    intro j k l f g e
    rw [← v.nat,← v.nat]
    apply v.val_eq
    change naturals.map _ (naturals.map (SimplexCategory.δ j.val).op a.y) =
      naturals.map _ (naturals.map (SimplexCategory.δ k.val).op a.y)
    rw [← FunctorToTypes.map_comp_apply,← FunctorToTypes.map_comp_apply,← op_comp,← op_comp,e]

theorem solve (cl : Closed v.dom) (hp : Inner p) :
    ∃ z : E _⦋n+2⦌, p.app _ z = b.app _ a.y ∧
      ∀ {t} (θ : t.unop ⟶ ⦋n+2⦌) (h : naturals.map θ.op a.y ∈ v.dom.obj t),
        v.val _ h = E.map θ.op z := by
  have hm : ((horn v a).map p).Matches (b.app _ a.y) :=
    fun j => (FunctorToTypes.naturality _ _ b (SimplexCategory.δ j.val).op _).symm.trans
      (v.lies _ _).symm
  obtain ⟨z,hz,pz⟩ := hp a.pos a.last _ _ hm
  refine ⟨z,pz,?_⟩
  intro t θ h
  obtain ⟨j,u⟩ := a.avoid cl θ h
  let f := SimplexCategory.factor_δ (Right.arr θ) j.val
  have e : f ≫ SimplexCategory.δ j.val = θ := SimplexCategory.factor_δ_spec (Right.arr θ) j.val u
  refine (v.val_eq h _ ?_).trans ((v.nat f.op _ (a.old j)).trans
    ((congrArg (E.map f.op) (hz j).symm).trans ?_))
  · change naturals.map θ.op a.y = naturals.map f.op (naturals.map _ a.y)
    rw [← FunctorToTypes.map_comp_apply,← op_comp,e]
  change E.map f.op (E.map _ z) = _
  rw [← FunctorToTypes.map_comp_apply,← op_comp,e]

theorem add (cl : Closed v.dom) (hp : Inner p) :
    ∃ w : Part p b, Closed w.dom ∧ v ≤ w ∧ a.gap.x ∈ w.dom.obj _ := by
  obtain ⟨z,ez,hz⟩ := solve v a cl hp
  let A := a.grow
  have cover (t) (x : A.obj t) (h : x.val ∉ v.dom.obj t) :
      ∃ θ : t.unop ⟶ ⦋n+2⦌, naturals.map θ.op a.y = x.val :=
    a.cover (x.property.resolve_left h)
  let f (t) (x : A.obj t) := if h : x.val ∈ v.dom.obj t then v.val _ h
    else E.map (cover t x h).choose.op z
  have old (t) (x : A.obj t) (h : x.val ∈ v.dom.obj t) : f t x = v.val _ h := dif_pos h
  have cell (t) (x : A.obj t) (θ : t.unop ⟶ ⦋n+2⦌) (e : naturals.map θ.op a.y = x.val) :
      f t x = E.map θ.op z := by
    obtain ⟨x,hx⟩ := x
    change _ = x at e
    subst x
    unfold f
    split
    next h => exact hz _ h
    next h =>
      exact congrArg (fun g : t.unop ⟶ ⦋n+2⦌ => E.map g.op z)
        (a.unique (t := t) (cover t ⟨_,hx⟩ h).choose_spec)
  refine ⟨⟨A,fun {t} x h => f t ⟨x,h⟩,?_,?_⟩,a.closed cl,
    ⟨fun _ _ e => .inl e,fun _ _ e => old _ _ e⟩,
    .inr (by rw [a.supp];exact contained _)⟩
  · intro t s φ x h
    let w : A.obj s := ⟨_,A.map φ h⟩
    change f s w = E.map φ (f t ⟨x,h⟩)
    by_cases hx : x ∈ v.dom.obj t
    · rw [old t ⟨x,h⟩ hx,old _ w (v.dom.map φ hx)]
      exact v.nat _ _ _
    obtain ⟨θ,e⟩ := cover t ⟨x,h⟩ hx
    have k : naturals.map (φ.unop ≫ θ).op a.y = w.val := by
      rw [op_comp,FunctorToTypes.map_comp_apply,e]; rfl
    rw [cell _ _ _ e,cell _ _ _ k,op_comp,FunctorToTypes.map_comp_apply]
    rfl
  intro t x h
  change p.app t (f t ⟨x,h⟩) = _
  by_cases hx : x ∈ v.dom.obj t
  · rw [old _ _ hx,v.lies]
  obtain ⟨θ,e⟩ := cover t ⟨x,h⟩ hx
  rw [cell _ _ _ e,FunctorToTypes.naturality,ez,← FunctorToTypes.naturality]
  exact congrArg (b.app _) e
end Attachment

end GLCFoundations.FieldStages.Weights.Telescope.Ordinal
