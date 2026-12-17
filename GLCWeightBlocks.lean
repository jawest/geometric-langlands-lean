import GLCWeightEvaluate
/-! # Elimination on the two vertex blocks and transport of path values -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones
variable {p q m n : ℕ} {t s : SimplexCategoryᵒᵖ}

theorem uniqueL {i i' : V.{u} p} (h : L n i = L n i') : i = i' :=
  le_antisymm (L_le.mp h.le) (L_le.mp h.ge)

theorem uniqueR {j j' : V.{u} n} (h : R p j = R p j') : j = j' :=
  le_antisymm (R_le.mp h.le) (R_le.mp h.ge)

def casesLR (P : V.{u} (n+p+1) → Sort*) (l : ∀ x, P (L n x)) (r : ∀ y, P (R p y))
    (i : V.{u} (n+p+1)) : P i :=
  if h : ∃ x, i = L n x then h.choose_spec.symm ▸ l h.choose
  else ((split i).resolve_left h).choose_spec.symm ▸ r ((split i).resolve_left h).choose

theorem casesL (P : V.{u} (n+p+1) → Sort*) (l : ∀ x, P (L n x)) (r : ∀ y, P (R p y))
    (x : V.{u} p) : casesLR P l r (L n x) = l x := by
  have h : ∃ z, L n x = L n z := ⟨x,rfl⟩
  rw [casesLR,dif_pos h]
  have aux (z : V.{u} p) (e : L n x = L n z) : (e.symm ▸ l z : P (L n x)) = l x := by
    obtain rfl := uniqueL e
    rfl
  exact aux _ h.choose_spec

theorem casesR (P : V.{u} (n+p+1) → Sort*) (l : ∀ x, P (L n x)) (r : ∀ y, P (R p y))
    (y : V.{u} n) : casesLR P l r (R p y) = r y := by
  have h : ¬∃ z, R p y = L n z := by rintro ⟨z,e⟩; exact (ne_of_lt (sep z y)) e.symm
  rw [casesLR,dif_neg h]
  have aux (z : V.{u} n) (e : R p y = R p z) : (e.symm ▸ r z : P (R p y)) = r y := by
    obtain rfl := uniqueR e
    rfl
  exact aux _ ((split (R p y)).resolve_left h).choose_spec

variable {C : Type v} [Category.{u} C] [SimplicialCategory C] {A B D E : C}
def relabel (h : A = B) (g : D = E) : sHom A D ⟶ sHom B E where
  app _ a := move h g a
  naturality _ _ θ := by funext a; exact move_map h g a θ

theorem moved {A' B' : C} {e : A = A'} {f : B = B'} {h : A = D} {g : B = E}
    (r : A' = D) (s : B' = E) {a : (sHom A B).obj t} {b : (sHom A' B').obj t}
    (w : move h g a = move r s b) : move e f a = b := by
  subst A' B' D E
  exact w

theorem strictComp {f : A ⟶ B} {g : B ⟶ D} :
    (eHomEquiv SSet (f ≫ g)).app t PUnit.unit =
      (sHomComp A B D).app t ((eHomEquiv SSet f).app t PUnit.unit,
        (eHomEquiv SSet g).app t PUnit.unit) := by
  rw [eHomEquiv_comp]; rfl

end GLCFoundations.FieldStages.Weights
