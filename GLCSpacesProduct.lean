import GLCSpacesBox
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces
open CoherentNerve.Span (turn reverse turn_turn turn_comp clock)
open CoherentNerve.Right (arr)
open Cylinder (revTime revTime_map revTime_clock)
open EndpointPath (I)
open scoped Classical
variable {X Y Z : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}

variable {B : SSet.{u}} (j : B ⟶ X) (k : Fin (n+2))

def image : X.Subcomplex where
  obj t := Set.range (j.app t)
  map φ _ h := by
    obtain ⟨x,rfl⟩ := h
    exact ⟨_,congrFun (j.naturality φ) x⟩

/-- Relative extension across a product with a horn.
The supplied map on the subobject is retained exactly. -/
theorem product_lift [Mono j] [SSet.KanComplex Y]
    (a : X ⊗ (Λ[n+1,k] : SSet) ⟶ Y) (b : B ⊗ Δ[n+1] ⟶ Y)
    (h : j ▷ (Λ[n+1,k] : SSet) ≫ a = B ◁ Λ[n+1,k].ι ≫ b) :
    ∃ g : X ⊗ Δ[n+1] ⟶ Y, X ◁ Λ[n+1,k].ι ≫ g = a ∧ j ▷ (Δ[n+1] : SSet) ≫ g = b := by
  let A := box (image j) k
  have aux (t) (x : A.obj t) (e : x.val.2 ∉ Λ[n+1,k].obj t) :
      ∃ z, j.app t z = x.val.1 := x.property.resolve_right e
  let w (t) (x : A.obj t) :=
    if e : x.val.2 ∈ Λ[n+1,k].obj t then a.app t (x.val.1,⟨x.val.2,e⟩)
    else b.app t ((aux t x e).choose,x.val.2)
  have horn (t) (x : A.obj t) (e : x.val.2 ∈ Λ[n+1,k].obj t) :
      w t x = a.app t (x.val.1,⟨x.val.2,e⟩) := dif_pos e
  have side (t) (x : A.obj t) (z) (e : j.app t z = x.val.1) :
      w t x = b.app t (z,x.val.2) := by
    unfold w
    split
    next q =>
      rw [← e]
      exact congrFun (NatTrans.congr_app h t) (z,⟨x.val.2,q⟩)
    next q =>
      have inj := (mono_iff_injective (j.app t)).mp ((NatTrans.mono_iff_mono_app _).mp
        (inferInstance : Mono j) t)
      rw [inj ((aux t x q).choose_spec.trans e.symm)]
  have nat (t s) (φ : t ⟶ s) (x : A.obj t) :
      w s ((A : SSet).map φ x) = Y.map φ (w t x) := by
    rcases x.property with ⟨z,hz⟩|e
    · have hz' : j.app s (B.map φ z) = ((A : SSet).map φ x).val.1 :=
        (congrFun (j.naturality φ) z).trans (congrArg (X.map φ) hz)
      rw [side _ _ _ hz,side _ _ _ hz']
      exact congrFun (b.naturality φ) (z,x.val.2)
    rw [horn _ _ e,horn s ((A : SSet).map φ x) (Λ[n+1,k].map φ e)]
    exact congrFun (a.naturality φ) (x.val.1,⟨x.val.2,e⟩)
  obtain ⟨g,hg⟩ := extend_box (image j) k
    {app := w, naturality := fun t s φ => funext (nat t s φ)}
  refine ⟨g,?_,?_⟩
  · apply NatTrans.ext
    funext t x
    let v : A.obj t := ⟨(x.1,x.2.val),Or.inr x.2.property⟩
    exact (congrFun (NatTrans.congr_app hg t) v).trans (horn t v x.2.property)
  apply NatTrans.ext
  funext t x
  let v : A.obj t := ⟨(j.app t x.1,x.2),Or.inl ⟨x.1,rfl⟩⟩
  exact (congrFun (NatTrans.congr_app hg t) v).trans (side t v x.1 rfl)

theorem absolute [SSet.KanComplex Y] (a : X ⊗ (Λ[n+1,k] : SSet) ⟶ Y) :
    ∃ g : X ⊗ Δ[n+1] ⟶ Y, X ◁ Λ[n+1,k].ι ≫ g = a := by
  let A : X.Subcomplex := ⊥
  let i : (box A k : SSet) ⟶ X ⊗ (Λ[n+1,k] : SSet) :=
    { app := fun _ x => (x.val.1,⟨x.val.2,x.property.resolve_left (fun h => h)⟩)
      naturality := fun _ _ _ => rfl }
  obtain ⟨g,hg⟩ := extend_box A k (i ≫ a)
  exact ⟨g,NatTrans.ext (funext fun t => funext fun x =>
    congrFun (NatTrans.congr_app hg t) ⟨(x.1,x.2.val),Or.inr x.2.property⟩)⟩

end GLCFoundations.Spaces
