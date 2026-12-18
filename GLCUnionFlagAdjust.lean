import GLCUnionFlagConnect
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Coverage
variable {X P Y : SSet.{u}} {A B D E : X.Subcomplex} {Q : P.Subcomplex}
variable {s t : SimplexCategoryᵒᵖ}

theorem adjust [SSet.KanComplex Y] (w : Wall A D Q Y) (l : E ≤ D)
    (hd : Extends A D) (he : Extends A E) (g : Total E P Y) (hg : Fits (w.down l) g) :
    ∃ v : Total D P Y, Fits w v ∧ Agree v g := by
  obtain ⟨v,hv⟩ := hd w
  obtain ⟨k,h0,h1,hk⟩ := connect (w.down l) (down v l) g (fun {_} _ _ _ _ => hv _ _ _ _) hg he
  let C := frame (A ⊔ E) D Q
  let b t (x : D.obj t) (p : P.obj t) (i : I.obj t) :=
    if h : x.val ∈ E.obj t then k.app t (⟨x.val,h⟩,p,i) else v.app t (x,p)
  have old t (x : D.obj t) p i (h : x.val ∈ E.obj t) :
      b t x p i = k.app t (⟨x.val,h⟩,p,i) := dif_pos h
  have stay t (x : D.obj t) p i (h : x.val ∈ A.obj t ∨ p ∈ Q.obj t) :
      b t x p i = v.app t (x,p) := by
    unfold b
    split
    next he => exact hk t ⟨x.val,he⟩ p i h
    rfl
  let m : (C : SSet) ⊗ I ⟶ Y := {
    app t z := b t z.1.val.1 z.1.val.2 z.2
    naturality := by
      intro t s f
      funext z
      obtain ⟨⟨⟨x,p⟩,h⟩,i⟩ := z
      change b s ((D : SSet).map f x) (P.map f p) (I.map f i) = Y.map f (b t x p i)
      by_cases e : x.val ∈ E.obj t
      · rw [old t x _ _ e,old s ((D : SSet).map f x) _ _ (E.map f e)]
        exact congrFun (k.naturality f) (⟨x.val,e⟩,p,i)
      have ht : x.val ∈ A.obj t ∨ p ∈ Q.obj t := h.imp_left (fun a => Or.resolve_right a e)
      rw [stay t x _ _ ht,stay s _ _ _ (ht.imp (fun a => A.map f a) (fun a => Q.map f a))]
      exact congrFun (v.naturality f) (x,p) }
  have start t (x : C.obj t) : m.app t (x,clock t 0) = v.app t x.val := by
    change b t _ _ _ = _
    unfold b
    split
    next h => exact h0 t ⟨_,h⟩ _
    rfl
  obtain ⟨H,_,e⟩ := Spaces.forward C v m start
  refine ⟨endpoint _ 1 ≫ H,?_,?_⟩
  · intro t x h p a
    exact (e t ⟨(⟨x,h⟩,p),a.imp_left Or.inl⟩ _).trans
      ((stay t ⟨x,h⟩ p _ a).trans (hv _ _ _ a))
  intro t x h r p
  exact (e t ⟨(⟨x,h⟩,p),Or.inl (Or.inr r)⟩ _).trans
    ((old t ⟨x,h⟩ p _ r).trans (h1 _ _ _))

end Coverage
end GLCFoundations.Spaces.Subsets
