import GLCUnionFlagAdjust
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

variable {J : Type u} (B : Finset J → X.Subcomplex)
variable (mono : ∀ {i j}, i ≤ j → B i ≤ B j)
variable (meet : ∀ i j, B i ⊓ B j ≤ B (i ⊓ j))

theorem collect {ι : Type u} {K : ι → X.Subcomplex} (w : Wall A D Q Y)
    (l : ∀ i, K i ≤ D) (c : ∀ {t} (x : X.obj t), x ∈ D.obj t → ∃ i, x ∈ (K i).obj t)
    (g : ∀ i, Total (K i) P Y) (h : ∀ i, Fits (w.down (l i)) (g i))
    (a : ∀ i j, Agree (g i) (g j)) :
    ∃ v : Total D P Y, Fits w v ∧ ∀ i, Agree v (g i) := by
  let b (t) (x : D.obj t) (p : P.obj t) :=
    (g (c x.val x.property).choose).app t (⟨x.val,(c x.val x.property).choose_spec⟩,p)
  have r t (x : D.obj t) p i (e : x.val ∈ (K i).obj t) :
      b t x p = (g i).app t (⟨x.val,e⟩,p) := a _ i _ _ e p
  let v : Total D P Y := {
    app t z := b t z.1 z.2
    naturality := by
      intro t s f
      funext z
      obtain ⟨x,p⟩ := z
      obtain ⟨i,e⟩ := c x.val x.property
      change b s ((D : SSet).map f x) (P.map f p) = Y.map f (b t x p)
      rw [r t x p i e,r s ((D : SSet).map f x) _ i ((K i).map f e)]
      exact congrFun ((g i).naturality f) (⟨_,e⟩,p) }
  exact ⟨v,fun {_} x d p e => h (c x d).choose _ (c x d).choose_spec p e,
    fun i {_} x d m p => r _ ⟨x,d⟩ p i m⟩

def rank (D : X.Subcomplex) (n : ℕ) : X.Subcomplex where
  obj t x := ∃ i, B i ≤ D ∧ i.card < n ∧ x ∈ (B i).obj t
  map f _ h := by obtain ⟨i,l,g,e⟩ := h;exact ⟨i,l,g,(B i).map f e⟩

theorem below (D : X.Subcomplex) (n : ℕ) : rank B D n ≤ D := by
  rintro t x ⟨i,l,_,h⟩
  exact l t h

theorem grows (D : X.Subcomplex) {m n : ℕ} (e : m ≤ n) : rank B D m ≤ rank B D n := by
  rintro t x ⟨i,l,h,z⟩
  exact ⟨i,l,lt_of_lt_of_le h e,z⟩

include mono meet in
theorem overlap (D : X.Subcomplex) (i : Finset J) (n : ℕ) :
    rank B D n ⊓ B i = rank B (D ⊓ B i) n := by
  refine le_antisymm ?_ ?_
  · rintro t x ⟨⟨j,l,h,r⟩,s⟩
    exact ⟨j ⊓ i,le_inf ((mono inf_le_left).trans l) (mono inf_le_right),
      lt_of_le_of_lt (Finset.card_le_card (show j ⊓ i ≤ j from inf_le_left)) h,meet _ _ _ ⟨r,s⟩⟩
  rintro t x ⟨j,l,h,r⟩
  exact ⟨⟨j,l.trans inf_le_left,h,r⟩,(l.trans inf_le_right) _ r⟩

end Coverage
end GLCFoundations.Spaces.Subsets
