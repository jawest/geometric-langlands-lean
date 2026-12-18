import GLCUnionFlagWall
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

abbrev Move (D : X.Subcomplex) := (D : SSet) ⊗ I ⟶ (D : SSet)
def Preserves (A : X.Subcomplex) (H : Move D) :=
  ∀ {t} (x : D.obj t), x.val ∈ A.obj t → ∀ i, (H.app t (x,i)).val ∈ A.obj t

def Along (w : Wall A D Q Y) (f : (D : SSet) ⟶ (D : SSet)) :=
  ∃ v : Total D P Y, ∀ {t} (x : D.obj t) (p : P.obj t) (_e : x.val ∈ A.obj t ∨ p ∈ Q.obj t)
    (e' : (f.app t x).val ∈ A.obj t ∨ p ∈ Q.obj t),
    v.app t (x,p) = w.val _ (f.app t x).property p e'

def turnWall (w : Wall A D Q Y) (H : Move D) (h : Preserves A H) :
    (frame A D Q : SSet) ⊗ I ⟶ Y where
  app t z := w.val _ (H.app t (z.1.val.1,z.2)).property z.1.val.2
    (z.1.property.imp (fun a => h _ a _) id)
  naturality := by
    intro t s f
    funext z
    let u := z.1.val
    let x := H.app t (u.1,z.2)
    have e : H.app s ((D : SSet).map f u.1,I.map f z.2) = (D : SSet).map f x :=
      congrFun (H.naturality f) (u.1,z.2)
    have l := w.nat f x.val x.property u.2 (z.1.property.imp (fun a => h _ a _) id)
    refine Eq.trans ?_ l
    exact (show ∀ (a b : D.obj s), a = b → ∀ (ha : a.val ∈ A.obj s ∨ P.map f u.2 ∈ Q.obj s)
        (hb : b.val ∈ A.obj s ∨ P.map f u.2 ∈ Q.obj s),
        w.val _ a.property _ ha = w.val _ b.property _ hb from by rintro a _ rfl ha hb; rfl)
      _ _ e _ _

variable [SSet.KanComplex Y]
theorem turn (w : Wall A D Q Y) (H : Move D) (h : Preserves A H) (i j : Fin 2)
    (e : Along w (endpoint _ i ≫ H)) : Along w (endpoint _ j ≫ H) := by
  obtain ⟨v,hv⟩ := e
  let g := turnWall w H h
  have l (t) (x : (frame A D Q).obj t) : g.app t (x,clock t i) = v.app t x.val :=
    (hv x.val.1 x.val.2 x.property (x.property.imp (fun a => h _ a _) id)).symm
  have a : ∃ k : ((D : SSet) ⊗ P) ⊗ I ⟶ Y,
      ∀ t (x : (frame A D Q).obj t) r, k.app t (x.val,r) = g.app t (x,r) := by
    fin_cases i
    · obtain ⟨k,_,hk⟩ := Spaces.forward _ v g l
      exact ⟨k,hk⟩
    obtain ⟨k,_,hk⟩ := Spaces.backward _ v g l
    exact ⟨k,hk⟩
  obtain ⟨k,hk⟩ := a
  exact ⟨endpoint _ j ≫ k,fun {_} x p e _ => hk _ ⟨(x,p),e⟩ _⟩


theorem retracts (H G : Move D) (h : Preserves A H) (g : Preserves A G)
    (a : ∀ t (x : D.obj t), (H.app t (x,clock t 0)).val ∈ A.obj t)
    (b : endpoint _ 1 ≫ H = endpoint _ 1 ≫ G)
    (c : endpoint _ 0 ≫ G = 𝟙 _) : Extends A D := by
  intro P Y _ Q w
  have v : Along w (endpoint _ 0 ≫ H) := by
    let f := endpoint _ 0 ≫ H
    let k : (D : SSet) ⊗ P ⟶ (frame A D Q : SSet) := {
      app t z := ⟨(f.app t z.1,z.2),Or.inl (a t z.1)⟩
      naturality := by
        intro t s φ
        funext z
        exact Subtype.ext (Prod.ext (congrFun (f.naturality φ) z.1) rfl) }
    exact ⟨k ≫ w.hom,by intros; rfl⟩
  have l := turn w H h 0 1 v
  rw [b] at l
  have r := turn w G g 1 0 l
  rw [c] at r
  obtain ⟨m,hm⟩ := r
  exact ⟨m,fun {_} x h p e => hm ⟨x,h⟩ p e e⟩

end Coverage
end GLCFoundations.Spaces.Subsets
