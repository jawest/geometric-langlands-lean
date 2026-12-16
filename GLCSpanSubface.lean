import GLCSpanMask

/-! # The subcube through a specified vertex -/
open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Span.Under
open Corner Right
variable {n m l : ℕ} {t s : SimplexCategoryᵒᵖ}


variable (i : V.{u} n)
def subface : SSet.{u} where
  obj t := { a : (Box n).obj t // Through a i }
  map θ a := ⟨(Box n).map θ a.val,fun _ => a.property _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def inc : subface i ⟶ Box n where
  app _ x := x.val
  naturality _ _ _ := rfl

def legPart : subface i ⟶ leg i where
  app _ x := suffix x.property
  naturality _ _ _ := by funext a; exact flags_ext (fun _ => rfl)

theorem suffix_same {a b : (Box n).obj t} (h : Through a i) (h' : Through b i)
    (e : ∀ r j, i ≤ j → (j ∈ a r ↔ j ∈ b r)) : suffix h = suffix h' := by
  apply flags_ext
  intro r
  ext x
  constructor
  · rintro (⟨j,hj,p,rfl⟩|rfl)
    · exact .inl ⟨_,(e r j p).mp hj,p,rfl⟩
    exact .inr rfl
  rintro (⟨j,hj,p,rfl⟩|rfl)
  · exact .inl ⟨_,(e r j p).mpr hj,p,rfl⟩
  exact .inr rfl

def clearBox (n : ℕ) : Box.{u} n ⟶ Box.{u} n where
  app t _ := empty n t
  naturality _ _ _ := rfl

end GLCFoundations.CoherentNerve.Span.Under
